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
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom.scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.well_nigh_affine_coarse_mod_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_components_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_induced_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_induced_etale_pieces_open_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_presentation_pullback_paste
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.pullback_stack_chart_factors
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_geometric_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_q_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_modification_of_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.pointTrans_schemeStackMap_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
/-- Chart factorization in the affine base change step: in the situation of the
invariant-spectrum step, given the pulled-back presentation `vS : h_P ->` the
2-fibre product of the double chart and `B` over `M i j` with `p1 : P -> B` and
an affine relation groupoid `G` for `vS`, the map on `P`-points of a morphism
from that fibre product to an affine scheme factors uniquely through `p1`.
This is the flat base change of the invariant equalizer (Stacks Tags 0DUQ,
0DUS, 0DUP), proved on saturated affine pieces and glued; it is not assumed
that `G` itself descends. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_triple_initial_base_change_affine_affine_initial_descent_sections_affine_initial_chart_factor"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_affineInitial_descent_sections_affineInitial_chartFactor (X : StackInGroupoids.{u})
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
    (htLfp : LocallyOfFinitePresentation G.target) (htSurj : Surjective G.target)
    (A : Scheme.{u}) (_hA : IsAffine A)
    (θ : StackInGroupoids.Hom
      (twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
        (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))
      (schemeStack A))
    (α : P ⟶ A)
    (hαmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vS.vcomp θ) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map α)))) :
    ∃! e : B ⟶ A, p1 ≫ e = α := by
  classical
  have : IsAffine B := _hB
  have : Etale b := _hb
  have : IsAffine P := hP
  have : IsAffine R := hR
  have : IsAffine A := _hA
  -- Step 1: Induced étale maps `mi'`, `mj'` for `ψij` and open cover by affine coarse pieces.
  let bform : StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) :=
    HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom
  let F := twoFibreProductStack
    (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
    bform
  let fstF : StackInGroupoids.Hom F (twoFibreProductStack (f i) (f j)) :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ψij bform
  let sndF : StackInGroupoids.Hom F (schemeStack B) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij bform
  obtain ⟨mi', mj', hmi'_et, hmj'_et, hmi'_mod, hmj'_mod⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale X hX (W i) (W j)
      (hW i) (hW j) (V i) (V j) (hV i) (hV j) (v i) (v j) (hv i) (hv j) (f i) (f j)
      (hf_et i) (hf_sep i) (hf_stab i) (hf_et j) (hf_sep j) (hf_stab j)
      (U i) (U j) (hU i) (hU j) (w i) (w j) (hw_init i) (hw_init j) (M i j) ψij _hψij_init
  obtain ⟨K, Uk, ek, O, ok, wk, Ak, hAk, ak, hUk, ho_open, ha_rep, hw_init_k, hmod_k,
      hek_open, hek_cov⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_piecesOpenCover
      X hX (W i) (W j) (hW i) (hW j) (V i) (V j) (hV i) (hV j) (v i) (v j)
      (hv i) (hv j) (f i) (f j)
      (hf_et i) (hf_sep i) (hf_stab i) (hf_et j) (hf_sep j) (hf_stab j)
      (U i) (U j) (hU i) (hU j) (w i) (w j) (hw_init i) (hw_init j)
      (M i j) ψij _hψij_init mi' mj' hmi'_mod hmj'_mod
  -- Helper: `isoOfMod` upgrades a modification into a groupoid-valued stack to an iso.
  have isoOfMod : ∀ {G₁ G₂ : SchPseudofunctor.{u}} {η₁ η₂ : G₁ ⟶ G₂},
      (∀ T : Scheme.{u}, IsGroupoid ↥(G₂.obj ⟨op T⟩)) →
      Nonempty (Pseudofunctor.StrongTrans.Modification η₁ η₂) →
      Nonempty (@Iso (G₁ ⟶ G₂) Pseudofunctor.StrongTrans.homCategory η₁ η₂) := by
    intro G₁ G₂ η₁ η₂ hG ⟨m⟩
    haveI : ∀ t, IsGroupoid ↥(G₂.obj t) := by
      rintro ⟨⟨T⟩⟩
      exact hG T
    have hIsoI : ∀ t, IsIso (m.app t) :=
      fun t => Cat.Hom₂.isIso_of_isIso_app (m.app t)
    exact ⟨Pseudofunctor.StrongTrans.isoMk (fun t => @asIso _ _ _ _ (m.app t) (hIsoI t))
      (fun g => m.naturality g)⟩
  -- Helper: fppf separation for `yoneda.obj A`.
  have fppf_cancel : ∀ {T Z : Scheme.{u}} (p : Z ⟶ T),
      Flat p → LocallyOfFinitePresentation p → Surjective p →
      ∀ {g₁ g₂ : T ⟶ A}, p ≫ g₁ = p ≫ g₂ → g₁ = g₂ := by
    intro T Z p hpFlat hpLfp hpSurj g₁ g₂ hEq
    haveI : Flat p := hpFlat
    haveI : LocallyOfFinitePresentation p := hpLfp
    haveI : Surjective p := hpSurj
    have hPsh : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj A) :=
      (isSheaf_iff_isSheaf_of_type _ (yoneda.obj A)).2
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
    have hPsh' : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj A) :=
      (isSheaf_iff_isSheaf_of_type _ _).1 hPsh
    have hr : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology T :=
      Precoverage.generate_mem_toGrothendieck p.singleton_mem_fppfPrecoverage
    have hsep : Presieve.IsSeparatedFor (yoneda.obj A)
        (Sieve.generate (Presieve.singleton p)).arrows :=
      hPsh'.isSeparated _ hr
    have hsep' : Presieve.IsSeparatedFor (yoneda.obj A) (Presieve.singleton p) :=
      Presieve.isSeparatedFor_iff_generate.mpr hsep
    exact Presieve.isSeparatedFor_singleton.mp hsep' hEq
  -- Step 2: Each piece `O k` is an algebraic stack, has `qk : Ak k ⟶ Uk k` surjective,
  -- and has `haff_k` (initiality among affine schemes).
  have hOk_alg : ∀ k : K, IsAlgebraicStack (O k) := by
    intro k
    have hrep_o : IsRepresentableWith
        (fun Y T (r : Y ⟶ yoneda.obj T) =>
          ∃ (Z : Scheme.{u}) (ei : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
            ei.hom ≫ r = yoneda.map p ∧ IsOpenImmersion p) (ok k) :=
      ⟨(O k).isGroupoid, (twoFibreProductStack (f i) (f j)).isGroupoid, ho_open k⟩
    have hD_alg : IsAlgebraicStack (twoFibreProductStack (f i) (f j)) :=
      twoFibreProduct_isAlgebraicStack (f i) (f j) (hW i) hX (hW j)
    exact isAlgebraicStack_of_open_substack (ok k) hD_alg hrep_o
  have haff_k : ∀ (k : K) (A' : Scheme.{u}) (_hA' : IsAffine A')
      (h : StackInGroupoids.Hom (O k) (schemeStack A')),
      ∃! d' : Uk k ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((wk k).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d'))) h) := by
    intro k A' _ h
    obtain ⟨δ, hδ, hδuniq⟩ := hw_init_k k (AlgSpace.ofScheme.obj A') h
    let FF := Functor.FullyFaithful.ofFullyFaithful AlgSpace.ofScheme
    refine ⟨FF.preimage δ, ?_, ?_⟩
    · obtain ⟨μ⟩ := hδ
      have hdmap : AlgSpace.ofScheme.map (FF.preimage δ) = δ := FF.map_preimage δ
      have hdhom : δ.hom = yoneda.map (FF.preimage δ) := by
        rw [← hdmap]
        simpa using AlgSpace.ofScheme_map_hom (FF.preimage δ)
      rw [hdhom] at μ
      exact ⟨μ⟩
    · intro d' hd'
      obtain ⟨μ⟩ := hd'
      have hδ' : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((wk k).vcomp (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map d').hom)) h) := by
        rw [AlgSpace.ofScheme_map_hom d']
        exact ⟨μ⟩
      obtain ⟨μδ⟩ := hδ'
      have hmap : AlgSpace.ofScheme.map d' = δ := hδuniq _ ⟨μδ⟩
      calc d' = FF.preimage (AlgSpace.ofScheme.map d') := (FF.preimage_map d').symm
        _ = FF.preimage δ := congrArg FF.preimage hmap
  have hqk_ex : ∀ k : K, ∃ qk : Ak k ⟶ Uk k,
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((ak k).vcomp (wk k)) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map qk))) ∧
      Surjective qk := by
    intro k
    obtain ⟨q, hqint_q, hqsurj_q, -, hqmod_q⟩ :=
      wellNighAffine_coarse_mod_map (W := ⟨O k, wk k⟩) (hOk_alg k) (Ak k) (hAk k) (ak k)
        (ha_rep k) (Uk k) (wk k) (hw_init_k k)
    exact ⟨q, hqmod_q, hqsurj_q⟩
  choose qk hmodqk hqksurj using hqk_ex
  -- Step 3: Geometric injectivity of `ψij` (from `hw_init i`, `hw_init j`, `hmi'`, `hmj'`,
  -- and stabilizer preservation of `f j`).
  have hψij_geomInj : ∀ (L : Type u) [Field L] [IsAlgClosed L]
      (x x' : (twoFibreProductStack (f i) (f j)).toSchPseudofunctor.obj
        ⟨op (Spec (.of L))⟩),
      pt (yoneda.obj (M i j)) ((ψij.app ⟨op (Spec (.of L))⟩).toFunctor.obj x) =
        pt (yoneda.obj (M i j)) ((ψij.app ⟨op (Spec (.of L))⟩).toFunctor.obj x') →
      Nonempty (x ≅ x') := by
    intro L _ _ x x' hx
    have hv_i_rep : IsRepresentableWith
        (fun Y T q => ∃ (Z : Scheme.{u}) (ei : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          ei.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) (v i) :=
      ⟨(schemeStack (V i)).isGroupoid, (W i).isGroupoid, hv i⟩
    have hv_j_rep : IsRepresentableWith
        (fun Y T q => ∃ (Z : Scheme.{u}) (ei : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          ei.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) (v j) :=
      ⟨(schemeStack (V j)).isGroupoid, (W j).isGroupoid, hv j⟩
    have hw_i_inj := wellNighAffine_coarse_geometric_injective (W i) (hW i)
      (V i) (hV i) (v i) hv_i_rep (U i) (hU i) (w i) (hw_init i)
    have hw_j_inj := wellNighAffine_coarse_geometric_injective (W j) (hW j)
      (V j) (hV j) (v j) hv_j_rep (U j) (hU j) (w j) (hw_init j)
    have hpt_i : pt (yoneda.obj (U i))
        (((w i).app ⟨op (Spec (.of L))⟩).toFunctor.obj
          (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).app
            ⟨op (Spec (.of L))⟩).toFunctor.obj x)) =
        pt (yoneda.obj (U i))
        (((w i).app ⟨op (Spec (.of L))⟩).toFunctor.obj
          (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).app
            ⟨op (Spec (.of L))⟩).toFunctor.obj x')) := by
      have hm := (modification_pointwise_iff.mp hmi'_mod) (Spec (.of L)) x
      have hm' := (modification_pointwise_iff.mp hmi'_mod) (Spec (.of L)) x'
      have hcomp : ∀ y, pt (yoneda.obj (U i))
          (((ψij.vcomp (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map mi').hom)).app ⟨op (Spec (.of L))⟩).toFunctor.obj y) =
          pt (yoneda.obj (M i j)) ((ψij.app ⟨op (Spec (.of L))⟩).toFunctor.obj y) ≫ mi' :=
        fun _ => rfl
      rw [show pt (yoneda.obj (U i))
          (((w i).app ⟨op (Spec (.of L))⟩).toFunctor.obj
            (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).app
              ⟨op (Spec (.of L))⟩).toFunctor.obj x)) =
          pt (yoneda.obj (U i))
          (((ψij.vcomp (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map mi').hom)).app ⟨op (Spec (.of L))⟩).toFunctor.obj x) from
          hm.symm,
        hcomp x, hx, ← hcomp x']
      exact hm'
    have hpt_j : pt (yoneda.obj (U j))
        (((w j).app ⟨op (Spec (.of L))⟩).toFunctor.obj
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).app
            ⟨op (Spec (.of L))⟩).toFunctor.obj x)) =
        pt (yoneda.obj (U j))
        (((w j).app ⟨op (Spec (.of L))⟩).toFunctor.obj
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).app
            ⟨op (Spec (.of L))⟩).toFunctor.obj x')) := by
      have hm := (modification_pointwise_iff.mp hmj'_mod) (Spec (.of L)) x
      have hm' := (modification_pointwise_iff.mp hmj'_mod) (Spec (.of L)) x'
      have hcomp : ∀ y, pt (yoneda.obj (U j))
          (((ψij.vcomp (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map mj').hom)).app ⟨op (Spec (.of L))⟩).toFunctor.obj y) =
          pt (yoneda.obj (M i j)) ((ψij.app ⟨op (Spec (.of L))⟩).toFunctor.obj y) ≫ mj' :=
        fun _ => rfl
      rw [show pt (yoneda.obj (U j))
          (((w j).app ⟨op (Spec (.of L))⟩).toFunctor.obj
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).app
              ⟨op (Spec (.of L))⟩).toFunctor.obj x)) =
          pt (yoneda.obj (U j))
          (((ψij.vcomp (HodgeAtoms.Stack.ofPresheafHom
            (AlgSpace.ofScheme.map mj').hom)).app ⟨op (Spec (.of L))⟩).toFunctor.obj x) from
          hm.symm,
        hcomp x, hx, ← hcomp x']
      exact hm'
    obtain ⟨e₁⟩ := hw_i_inj L _ _ hpt_i
    obtain ⟨e₂⟩ := hw_j_inj L _ _ hpt_j
    obtain ⟨eiso, -⟩ := twoFibreProduct_exists_iso_of_components (f i) (f j)
      (Spec (.of L)) x x' e₁ e₂
      ((isStabilizerPreserving_iff (f j)).mp (hf_stab j) (Spec (.of L))
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).app
          ⟨op (Spec (.of L))⟩).toFunctor.obj x'))
    exact ⟨eiso⟩
  -- Step 4: Preimage property: if `t : h_T ⟶ D_{ij}` has `ψij ∘ t` factoring through
  -- `ek k : Uk k ⟶ M i j`, then `t` lifts to `O k` (since `ok k` is an open substack,
  -- `qk k` is surjective, and `ψij` is injective on geometric points).
  have hpreimage_O : ∀ (k : K) (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack (f i) (f j)))
      (u : T ⟶ Uk k),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (t.vcomp ψij) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (u ≫ ek k)))) →
      ∃ tO : StackInGroupoids.Hom (schemeStack T) (O k),
        Nonempty (Pseudofunctor.StrongTrans.Modification (tO.vcomp (ok k)) t) := by
    intro k T t u htu
    obtain ⟨mψ⟩ := htu
    obtain ⟨mdk⟩ := hmod_k k
    obtain ⟨mqq⟩ := hmodqk k
    obtain ⟨Rrep_o, Z, eZ, p, hεp, hpOpen⟩ := ho_open k T t
    haveI : IsOpenImmersion p := hpOpen
    have hpSurj : Surjective p := by
      refine ⟨fun x => ?_⟩
      let K₀ := AlgebraicClosure (T.residueField x)
      let κ : Spec (.of K₀) ⟶ T :=
        Spec.map (CommRingCat.ofHom (algebraMap (T.residueField x) K₀)) ≫
          T.fromSpecResidueField x
      have hκ_apply : ∀ s : Spec (.of K₀), κ.base s = x := by
        intro s
        exact T.fromSpecResidueField_apply x _
      let u₀ : Spec (.of K₀) ⟶ Uk k := κ ≫ u
      haveI : Surjective (qk k) := hqksurj k
      haveI : Surjective (pullback.snd (qk k) u₀) := inferInstance
      obtain ⟨w₀, -⟩ := Surjective.surj (f := pullback.snd (qk k) u₀) (default : Spec (.of K₀))
      let L := AlgebraicClosure ((pullback (qk k) u₀).residueField w₀)
      let α₀ : Spec (.of L) ⟶ pullback (qk k) u₀ :=
        Spec.map (CommRingCat.ofHom
            (algebraMap ((pullback (qk k) u₀).residueField w₀) L)) ≫
          (pullback (qk k) u₀).fromSpecResidueField w₀
      let ι : Spec (.of L) ⟶ Spec (.of K₀) := α₀ ≫ pullback.snd (qk k) u₀
      let a₀ : Spec (.of L) ⟶ Ak k := α₀ ≫ pullback.fst (qk k) u₀
      have ha₀ : a₀ ≫ qk k = ι ≫ κ ≫ u := by
        calc a₀ ≫ qk k = α₀ ≫ (pullback.fst (qk k) u₀ ≫ qk k) := Category.assoc _ _ _
          _ = α₀ ≫ (pullback.snd (qk k) u₀ ≫ u₀) := by rw [pullback.condition]
          _ = ι ≫ κ ≫ u := (Category.assoc _ _ _).symm
      let z₁ := (t.app ⟨op (Spec (.of L))⟩).toFunctor.obj ⟨⟨ι ≫ κ⟩⟩
      let y₂ := ((ak k).app ⟨op (Spec (.of L))⟩).toFunctor.obj ⟨⟨a₀⟩⟩
      let z₂ := ((ok k).app ⟨op (Spec (.of L))⟩).toFunctor.obj y₂
      have hψ₁ : pt (yoneda.obj (M i j))
          ((ψij.app ⟨op (Spec (.of L))⟩).toFunctor.obj z₁) = ι ≫ κ ≫ u ≫ ek k := by
        have h := modification_pointwise_iff.mp ⟨mψ⟩ (Spec (.of L)) ⟨⟨ι ≫ κ⟩⟩
        change pt (yoneda.obj (M i j))
            ((ψij.app ⟨op (Spec (.of L))⟩).toFunctor.obj z₁) =
          (ι ≫ κ) ≫ u ≫ ek k at h
        rw [Category.assoc] at h
        exact h
      have hψ₂ : pt (yoneda.obj (M i j))
          ((ψij.app ⟨op (Spec (.of L))⟩).toFunctor.obj z₂) = ι ≫ κ ≫ u ≫ ek k := by
        have h1 := hom_eq (yoneda.obj (M i j)) ((mdk.app ⟨op (Spec (.of L))⟩).toNatTrans.app y₂)
        have h2 := modification_pointwise_iff.mp ⟨mqq⟩ (Spec (.of L)) ⟨⟨a₀⟩⟩
        calc pt (yoneda.obj (M i j)) ((ψij.app ⟨op (Spec (.of L))⟩).toFunctor.obj z₂)
            = pt (yoneda.obj (Uk k)) (((wk k).app ⟨op (Spec (.of L))⟩).toFunctor.obj y₂) ≫ ek k :=
              h1
          _ = (a₀ ≫ qk k) ≫ ek k := congrArg (· ≫ ek k) h2
          _ = (ι ≫ κ ≫ u) ≫ ek k := by rw [ha₀]
          _ = ι ≫ κ ≫ u ≫ ek k := by simp [Category.assoc]
      obtain ⟨eiso⟩ := hψij_geomInj L z₂ z₁ (hψ₂.trans hψ₁.symm)
      let cp : CategoricalPullback
          ((ok k).app ⟨op (Spec (.of L))⟩).toFunctor
          (t.app ⟨op (Spec (.of L))⟩).toFunctor :=
        ⟨y₂, ⟨⟨ι ≫ κ⟩⟩, eiso⟩
      let r₀ : Rrep_o.space.obj (op (Spec (.of L))) := Rrep_o.pointOf cp
      let g : Spec (.of L) ⟶ Z := eZ.inv.app (op (Spec (.of L))) r₀
      have hgp : g ≫ p = ι ≫ κ := by
        have h1 : (eZ.inv ≫ eZ.hom ≫ Rrep_o.toBase).app (op (Spec (.of L))) r₀ = g ≫ p := by
          rw [hεp]; rfl
        have h2 : (eZ.inv ≫ eZ.hom ≫ Rrep_o.toBase).app (op (Spec (.of L))) r₀ =
            Rrep_o.toBase.app (op (Spec (.of L))) r₀ := by
          rw [Iso.inv_hom_id_assoc]
        exact h1.symm.trans (h2.trans (SpaceRep.toBase_pointOf Rrep_o cp))
      refine ⟨g.base default, ?_⟩
      have hpt : (g ≫ p).base default = (ι ≫ κ).base default := by rw [hgp]
      exact hpt.trans (hκ_apply (ι.base default))
    haveI : IsIso p := (isIso_iff_isOpenImmersion_and_surjective p).2 ⟨hpOpen, hpSurj⟩
    let ξ : Rrep_o.space.obj (op T) := eZ.hom.app (op T) (inv p)
    let cT := Rrep_o.objOf ξ
    have hsnd_pt : pt (yoneda.obj T) cT.snd = 𝟙 T := by
      have h1 : Rrep_o.toBase.app (op T) ξ = 𝟙 T := by
        have h2 := congrArg (fun k' : yoneda.obj Z ⟶ yoneda.obj T =>
          k'.app (op T) (inv p)) hεp
        simpa [ξ] using h2
      exact (SpaceRep.toBase_app Rrep_o (op T) ξ).trans h1
    have hcTsnd : cT.snd = ⟨⟨𝟙 T⟩⟩ := congrArg ULift.up (Discrete.ext hsnd_pt)
    let tO : StackInGroupoids.Hom (schemeStack T) (O k) :=
      pointTrans (O k).toSchPseudofunctor T cT.fst
    refine ⟨tO, ?_⟩
    have hm1 := pointTrans_schemeStackMap_modification T T (𝟙 T) (tO.vcomp (ok k))
    have hm3 := pointTrans_schemeStackMap_modification T T (𝟙 T) t
    have hmapId :
        ((O k).toSchPseudofunctor.map (𝟙 (op T)).toLoc).toFunctor.obj cT.fst ≅ cT.fst :=
      (Cat.Hom.toNatIso ((O k).toSchPseudofunctor.mapId ⟨op T⟩)).app cT.fst
    have hcomp_iso :
        (((tO.vcomp (ok k)).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅
          ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) :=
      ((ok k).app ⟨op T⟩).toFunctor.mapIso hmapId ≪≫
        cT.iso ≪≫ (t.app ⟨op T⟩).toFunctor.mapIso (eqToIso hcTsnd)
    have hm2 := exists_pointTrans_modification
      (twoFibreProductStack (f i) (f j)).toSchPseudofunctor T hcomp_iso.hom
    obtain ⟨i1⟩ := isoOfMod (twoFibreProductStack (f i) (f j)).isGroupoid hm1
    obtain ⟨i2⟩ := isoOfMod (twoFibreProductStack (f i) (f j)).isGroupoid hm2
    obtain ⟨i3⟩ := isoOfMod (twoFibreProductStack (f i) (f j)).isGroupoid hm3
    have hid_iso : ∀ (g : StackInGroupoids.Hom (schemeStack T)
        (twoFibreProductStack (f i) (f j))),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((HodgeAtoms.schemeStackMap (𝟙 T)).vcomp g) g) := by
      intro g
      have heq : HodgeAtoms.schemeStackMap (𝟙 T) =
          Pseudofunctor.ofPresheafMap (𝟙 (yoneda.obj T)) := by
        change Pseudofunctor.ofPresheafMap (yoneda.map (𝟙 T)) = _
        rw [yoneda.map_id]
      rw [heq]
      let ι := Pseudofunctor.ofPresheafMapId (yoneda.obj T)
      exact ⟨(Pseudofunctor.StrongTrans.whiskerRight ι.hom g ≫
        (Pseudofunctor.StrongTrans.leftUnitor g).hom).as⟩
    obtain ⟨i0⟩ := isoOfMod (twoFibreProductStack (f i) (f j)).isGroupoid (hid_iso (tO.vcomp (ok k)))
    obtain ⟨i4⟩ := isoOfMod (twoFibreProductStack (f i) (f j)).isGroupoid (hid_iso t)
    exact ⟨(i0.symm ≪≫ i1.symm ≪≫ i2 ≪≫ i3 ≪≫ i4).hom.as⟩
  -- Step 5: On any affine open `W ⟶ B` factoring through some `Uk k` via a flat map
  -- `eW : W ⟶ Uk k` (`eW ≫ ek k = ιW ≫ b`), build the chart `PW = Ak k ×_{Uk k} W`,
  -- apply `wellNighAffine_pullbackStack_chartFactors`, and compare with `α` on `P`-points.
  have hlocal_factor : ∀ (k : K) (W : Scheme.{u}) (_hWaff : IsAffine W)
      (ιW : W ⟶ B) (_hιW_open : IsOpenImmersion ιW)
      (eW : W ⟶ Uk k) (_hFlatW : Flat eW) (_hcomm : eW ≫ ek k = ιW ≫ b),
      ∃ eW_map : W ⟶ A,
        (∀ (T : Scheme.{u}) (tP : T ⟶ P) (tW : T ⟶ W),
          tP ≫ p1 = tW ≫ ιW → tW ≫ eW_map = tP ≫ α) ∧
        (∀ eW' : W ⟶ A,
          (∀ (T : Scheme.{u}) (tP : T ⟶ P) (tW : T ⟶ W),
            tP ≫ p1 = tW ≫ ιW → tW ≫ eW' = tP ≫ α) →
          eW' = eW_map) := by
    intro k W hWaff ιW hιW_open eW hFlatW hcomm
    haveI : IsAffine W := hWaff
    haveI : IsOpenImmersion ιW := hιW_open
    haveI : Flat eW := hFlatW
    haveI : IsAffine (Ak k) := hAk k
    haveI : IsAffine (Uk k) := hUk k
    let eWform : StackInGroupoids.Hom (schemeStack W) (schemeStack (Uk k)) :=
      HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map eW).hom
    let Ws := twoFibreProductStack (wk k) eWform
    let fstWs : StackInGroupoids.Hom Ws (O k) :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (wk k) eWform
    let sndWs : StackInGroupoids.Hom Ws (schemeStack W) :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (wk k) eWform
    let PW : Scheme.{u} := pullback (qk k) eW
    let e1 : PW ⟶ Ak k := pullback.fst (qk k) eW
    let p1W : PW ⟶ W := pullback.snd (qk k) eW
    have hpullPW : IsPullback e1 p1W (qk k) eW := IsPullback.of_hasPullback (qk k) eW
    obtain ⟨mqq⟩ := hmodqk k
    obtain ⟨mdk⟩ := hmod_k k
    have hptqq : ∀ (T : Scheme.{u}) (y : (schemeStack (Ak k)).toSchPseudofunctor.obj ⟨op T⟩),
        pt (yoneda.obj (Uk k)) ((((ak k).vcomp (wk k)).app ⟨op T⟩).toFunctor.obj y) =
          pt (yoneda.obj (Ak k)) y ≫ qk k := fun T y =>
      hom_eq (yoneda.obj (Uk k)) ((mqq.app ⟨op T⟩).toNatTrans.app y)
    have hptdk : ∀ (T : Scheme.{u}) (z : (O k).toSchPseudofunctor.obj ⟨op T⟩),
        pt (yoneda.obj (M i j)) ((((ok k).vcomp ψij).app ⟨op T⟩).toFunctor.obj z) =
          pt (yoneda.obj (Uk k)) (((wk k).app ⟨op T⟩).toFunctor.obj z) ≫ ek k := fun T z =>
      hom_eq (yoneda.obj (M i j)) ((mdk.app ⟨op T⟩).toNatTrans.app z)
    have hmodSk : Nonempty (Pseudofunctor.StrongTrans.Modification
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).vcomp (ak k)).vcomp (wk k))
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1W)).vcomp eWform)) := by
      apply modification_pointwise_iff.mpr
      intro T x
      have h1 := hptqq T
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).app ⟨op T⟩).toFunctor.obj x)
      have h2 : pt (yoneda.obj (Ak k))
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).app ⟨op T⟩).toFunctor.obj x) =
          pt (yoneda.obj PW) x ≫ e1 := rfl
      calc _ = (pt (yoneda.obj PW) x ≫ e1) ≫ qk k := by rw [← h2]; exact h1
        _ = pt (yoneda.obj PW) x ≫ (p1W ≫ eW) := by rw [Category.assoc, hpullPW.w]
        _ = _ := rfl
    obtain ⟨isoSk⟩ := isoOfMod (schemeStack (Uk k)).isGroupoid hmodSk
    let vSk : StackInGroupoids.Hom (schemeStack PW) Ws :=
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (wk k) eWform
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).vcomp (ak k))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1W)) isoSk
    have hmodSkFst : Nonempty (Pseudofunctor.StrongTrans.Modification
        (vSk.vcomp fstWs)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).vcomp (ak k))) :=
      ⟨(TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (wk k) eWform _ _ isoSk).hom.as⟩
    have hmodSkSnd : Nonempty (Pseudofunctor.StrongTrans.Modification
        (vSk.vcomp sndWs) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1W))) :=
      ⟨(TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (wk k) eWform _ _ isoSk).hom.as⟩
    have hCartWs : HodgeAtoms.Stack.IsTwoCartesian fstWs sndWs (wk k) eWform :=
      stackTwoFibreProductCartesianCell_isTwoCartesian (wk k) eWform
    obtain ⟨isoWs⟩ := hCartWs.twoCell
    have hptWs : ∀ (T : Scheme.{u}) (x : Ws.toSchPseudofunctor.obj ⟨op T⟩),
        pt (yoneda.obj (Uk k)) (((fstWs.vcomp (wk k)).app ⟨op T⟩).toFunctor.obj x) =
          pt (yoneda.obj (Uk k)) (((sndWs.vcomp eWform).app ⟨op T⟩).toFunctor.obj x) :=
      fun T x => hom_eq (yoneda.obj (Uk k))
        ((Pseudofunctor.StrongTrans.isoApp isoWs ⟨op T⟩).hom.toNatTrans.app x)
    have hmodF : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((fstWs.vcomp (ok k)).vcomp ψij)
        ((sndWs.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιW))).vcomp bform)) := by
      apply modification_pointwise_iff.mpr
      intro T x
      calc _ = pt (yoneda.obj (Uk k)) (((wk k).app ⟨op T⟩).toFunctor.obj
              ((fstWs.app ⟨op T⟩).toFunctor.obj x)) ≫ ek k :=
            hptdk T ((fstWs.app ⟨op T⟩).toFunctor.obj x)
        _ = pt (yoneda.obj (Uk k)) (((sndWs.vcomp eWform).app ⟨op T⟩).toFunctor.obj x) ≫ ek k :=
            congrArg (· ≫ ek k) (hptWs T x)
        _ = (pt (yoneda.obj W) ((sndWs.app ⟨op T⟩).toFunctor.obj x) ≫ eW) ≫ ek k := rfl
        _ = (pt (yoneda.obj W) ((sndWs.app ⟨op T⟩).toFunctor.obj x) ≫ ιW) ≫ b := by
            rw [Category.assoc, hcomm, ← Category.assoc]
        _ = _ := rfl
    obtain ⟨isoF⟩ := isoOfMod (schemeStack (M i j)).isGroupoid hmodF
    let liftF : StackInGroupoids.Hom Ws F :=
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ψij bform
        (fstWs.vcomp (ok k))
        (sndWs.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιW))) isoF
    have hmodFFst : Nonempty (Pseudofunctor.StrongTrans.Modification
        (liftF.vcomp fstF) (fstWs.vcomp (ok k))) :=
      ⟨(TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} ψij bform _ _ isoF).hom.as⟩
    have hmodFSnd : Nonempty (Pseudofunctor.StrongTrans.Modification
        (liftF.vcomp sndF)
        (sndWs.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιW)))) :=
      ⟨(TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} ψij bform _ _ isoF).hom.as⟩
    have hs_rep' : IsRepresentableWith
        (fun Y T (q : Y ⟶ yoneda.obj T) =>
          ∃ (Z : Scheme.{u}) (ei : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
            ei.hom ≫ q = yoneda.map p ∧
            IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
        (F := (schemeStack (Ak k)).toSchPseudofunctor)
        (G := (O k).toSchPseudofunctor) (ak k) :=
      ⟨(schemeStack (Ak k)).isGroupoid, (O k).isGroupoid, ha_rep k⟩
    have hptpaste : ∀ (T : Scheme.{u}) (x : T ⟶ Ak k) (y : T ⟶ W),
        pt (yoneda.obj (Uk k))
            ((((ak k).vcomp (wk k)).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) =
          (yoneda.map eW).app (op T) y →
        ∃! t : T ⟶ PW, t ≫ e1 = x ∧ t ≫ p1W = y := by
      intro T x y hxy
      have hmT := hptqq T (ULift.up (Discrete.mk x))
      have heq : x ≫ qk k = y ≫ eW := hmT.symm.trans hxy
      exact ⟨hpullPW.lift x y heq,
        ⟨hpullPW.lift_fst x y heq, hpullPW.lift_snd x y heq⟩,
        fun t ht => hpullPW.hom_ext
          (ht.1.trans (hpullPW.lift_fst x y heq).symm)
          (ht.2.trans (hpullPW.lift_snd x y heq).symm)⟩
    have hCartV : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack (Ak k)) vSk
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)) fstWs (ak k) :=
      presentationPullbackPaste (O k) Ws (Ak k) W PW (ak k)
        (AlgSpace.ofScheme.obj (Uk k)) (wk k) (yoneda.map eW) fstWs sndWs hCartWs e1 p1W
        hptpaste vSk (isoOfMod (O k).isGroupoid hmodSkFst)
        (isoOfMod (schemeStack W).isGroupoid hmodSkSnd)
    obtain ⟨cell, hcell⟩ := hCartV.exists_lift_isEquivalence
    let eL : StackInGroupoids.Hom (schemeStack PW) (twoFibreProductStack fstWs (ak k)) :=
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} fstWs (ak k) vSk
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)) cell
    let pr : StackInGroupoids.Hom (twoFibreProductStack fstWs (ak k)) Ws :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fstWs (ak k)
    have heL : eL.IsFiberwiseEquiv :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff eL).2 (fun b0 => hcell (op b0))
    have hpr : IsRepresentableWith
        (fun Y T (q : Y ⟶ yoneda.obj T) =>
          ∃ (Z : Scheme.{u}) (ei : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
            ei.hom ≫ q = yoneda.map p ∧
            IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) pr :=
      twoFiberProductFst_isRepresentableWith_gen fstWs (ak k) Ws.isGroupoid hs_rep'.1 hs_rep'
    have hvSkRep : IsRepresentableWith
        (fun Y T (q : Y ⟶ yoneda.obj T) =>
          ∃ (Z : Scheme.{u}) (ei : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
            ei.hom ≫ q = yoneda.map p ∧
            IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) vSk :=
      isRepresentableWith_of_iso
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} fstWs (ak k) vSk
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)) cell)
        (IsRepresentableWith.precomp_fiberwiseEquiv eL heL pr hpr)
    obtain ⟨φW, hφmod⟩ := schemeStackStrongTrans_exists_yonedaMap (vSk.vcomp (liftF.vcomp θ))
    have hφpt : ∀ (Y : Scheme.{u}) (a : Y ⟶ PW),
        pt (yoneda.obj A)
          (((vSk.vcomp (liftF.vcomp θ)).app ⟨op Y⟩).toFunctor.obj
            (show (schemeStack PW).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨a⟩⟩)) = a ≫ φW :=
      fun Y a => modification_pointwise_iff.mp hφmod Y ⟨⟨a⟩⟩
    obtain ⟨eW_map, heW_fac, heW_uniq⟩ := wellNighAffine_pullbackStack_chartFactors
      (O k) (hOk_alg k) (Ak k) (hAk k) (ak k) hs_rep' (Uk k) (wk k) (qk k) (hUk k)
      (hmodqk k) (haff_k k) W hWaff eW hFlatW Ws fstWs sndWs hCartWs PW e1 p1W
      hpullPW.w vSk hvSkRep hmodSkSnd hmodSkFst A _hA (liftF.vcomp θ) φW hφpt
    refine ⟨eW_map, ?_, ?_⟩
    · -- Compatibility with `α` on `P`-points lying over `W`, via `hpreimage_O` and `hvSkRep`.
      intro T tP tW htp
      let tP_hom : StackInGroupoids.Hom (schemeStack T) (schemeStack P) :=
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map tP)
      let tW_hom : StackInGroupoids.Hom (schemeStack T) (schemeStack W) :=
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map tW)
      let tF : StackInGroupoids.Hom (schemeStack T) F := tP_hom.vcomp vS
      let tD : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack (f i) (f j)) :=
        tF.vcomp fstF
      have hCartF : HodgeAtoms.Stack.IsTwoCartesian fstF sndF
          (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
          bform :=
        stackTwoFibreProductCartesianCell_isTwoCartesian
          (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
          bform
      obtain ⟨isoCartF⟩ := hCartF.twoCell
      have hmod_tD : Nonempty (Pseudofunctor.StrongTrans.Modification
          (tD.vcomp ψij) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ((tW ≫ eW) ≫ ek k)))) := by
        apply modification_pointwise_iff.mpr
        intro Y y
        have h1 := hom_eq (yoneda.obj (M i j))
          ((Pseudofunctor.StrongTrans.isoApp isoCartF ⟨op Y⟩).hom.toNatTrans.app
            ((tF.app ⟨op Y⟩).toFunctor.obj y))
        have h2 := modification_pointwise_iff.mp hp1mod Y
          ((tP_hom.app ⟨op Y⟩).toFunctor.obj y)
        calc pt (yoneda.obj (M i j)) ((tD.vcomp ψij).app ⟨op Y⟩ |>.toFunctor.obj y)
            = pt (yoneda.obj B) (((tF.vcomp sndF).app ⟨op Y⟩).toFunctor.obj y) ≫ b := h1
          _ = ((pt (yoneda.obj T) y ≫ tP) ≫ p1) ≫ b := congrArg (· ≫ b) h2
          _ = pt (yoneda.obj T) y ≫ (tP ≫ p1) ≫ b := by simp [Category.assoc]
          _ = pt (yoneda.obj T) y ≫ (tW ≫ ιW) ≫ b := by rw [htp]
          _ = pt (yoneda.obj T) y ≫ (tW ≫ eW) ≫ ek k := by
              rw [Category.assoc tW ιW b, ← hcomm, ← Category.assoc tW eW (ek k)]
          _ = _ := by simp only [Category.assoc]; rfl
      obtain ⟨tO, ⟨mO⟩⟩ := hpreimage_O k T tD (tW ≫ eW) hmod_tD
      have hmod_tWs : Nonempty (Pseudofunctor.StrongTrans.Modification
          (tO.vcomp (wk k)) (tW_hom.vcomp eWform)) := by
        apply modification_pointwise_iff.mpr
        intro Y y
        have h1 := hom_eq (yoneda.obj (M i j)) ((mdk.app ⟨op Y⟩).toNatTrans.app
          ((tO.app ⟨op Y⟩).toFunctor.obj y))
        have h2 := hom_eq (yoneda.obj (M i j))
          ((ψij.app ⟨op Y⟩).toFunctor.map ((mO.app ⟨op Y⟩).toNatTrans.app y))
        have h3 := modification_pointwise_iff.mp hmod_tD Y y
        have hcomp_eq : pt (yoneda.obj (Uk k)) (((tO.vcomp (wk k)).app ⟨op Y⟩).toFunctor.obj y) ≫
              ek k =
            pt (yoneda.obj (Uk k)) (((tW_hom.vcomp eWform).app ⟨op Y⟩).toFunctor.obj y) ≫
              ek k := by
          calc pt (yoneda.obj (Uk k)) (((tO.vcomp (wk k)).app ⟨op Y⟩).toFunctor.obj y) ≫ ek k
              = pt (yoneda.obj (M i j)) (((tO.vcomp ((ok k).vcomp ψij)).app ⟨op Y⟩).toFunctor.obj y) :=
                h1.symm
            _ = pt (yoneda.obj (M i j)) ((tD.vcomp ψij).app ⟨op Y⟩ |>.toFunctor.obj y) := h2
            _ = pt (yoneda.obj T) y ≫ (tW ≫ eW) ≫ ek k := h3
            _ = pt (yoneda.obj (Uk k)) (((tW_hom.vcomp eWform).app ⟨op Y⟩).toFunctor.obj y) ≫ ek k := by
                change pt (yoneda.obj T) y ≫ (tW ≫ eW) ≫ ek k =
                  ((pt (yoneda.obj T) y ≫ tW) ≫ eW) ≫ ek k
                simp only [Category.assoc]
        haveI : Mono (ek k) := (hek_open k).mono
        exact (cancel_mono (ek k)).mp hcomp_eq
      obtain ⟨iso_tWs⟩ := isoOfMod (schemeStack (Uk k)).isGroupoid hmod_tWs
      let tWs : StackInGroupoids.Hom (schemeStack T) Ws :=
        TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (wk k) eWform tO tW_hom iso_tWs
      have htWs_fst : Nonempty (Pseudofunctor.StrongTrans.Modification (tWs.vcomp fstWs) tO) :=
        ⟨(TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (wk k) eWform tO tW_hom iso_tWs).hom.as⟩
      have htWs_snd : Nonempty (Pseudofunctor.StrongTrans.Modification (tWs.vcomp sndWs) tW_hom) :=
        ⟨(TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (wk k) eWform tO tW_hom iso_tWs).hom.as⟩
      obtain ⟨mWsFst⟩ := htWs_fst
      obtain ⟨mWsSnd⟩ := htWs_snd
      obtain ⟨mFFst⟩ := hmodFFst
      obtain ⟨mFSnd⟩ := hmodFSnd
      obtain ⟨Rv, Z, εZ, p, hεp, -, hpFlat, hpLfp, hpSurj⟩ := hvSkRep.2.2 T tWs
      set ξ : Rv.space.obj (op Z) := εZ.hom.app (op Z) (𝟙 Z)
      set cZ := Rv.objOf ξ
      set qPW : Z ⟶ PW := pt (yoneda.obj PW) cZ.fst
      have hp_pt : pt (yoneda.obj T) cZ.snd = p := by
        have h1 : Rv.toBase.app (op Z) ξ = p := by
          have h2 := congrArg (fun k' : yoneda.obj Z ⟶ yoneda.obj T =>
            k'.app (op Z) (𝟙 Z)) hεp
          simpa [ξ] using h2
        exact (SpaceRep.toBase_app Rv (op Z) ξ).trans h1
      have hq_p1W : qPW ≫ p1W = p ≫ tW := by
        have h1 := modification_pointwise_iff.mp hmodSkSnd Z cZ.fst
        have h2 := hom_eq (yoneda.obj W) ((sndWs.app ⟨op Z⟩).toFunctor.map cZ.iso.hom)
        have h3 := modification_pointwise_iff.mp ⟨mWsSnd⟩ Z cZ.snd
        calc qPW ≫ p1W = pt (yoneda.obj W) (((vSk.vcomp sndWs).app ⟨op Z⟩).toFunctor.obj cZ.fst) :=
              h1.symm
          _ = pt (yoneda.obj W) (((tWs.vcomp sndWs).app ⟨op Z⟩).toFunctor.obj cZ.snd) := h2
          _ = pt (yoneda.obj T) cZ.snd ≫ tW := h3
          _ = p ≫ tW := by rw [hp_pt]
      have hq_φW : qPW ≫ φW = p ≫ tP ≫ α := by
        have h1 : qPW ≫ φW =
            pt (yoneda.obj A) (((vSk.vcomp (liftF.vcomp θ)).app ⟨op Z⟩).toFunctor.obj cZ.fst) := by
          have hcZfst : cZ.fst = ⟨⟨qPW⟩⟩ := congrArg ULift.up (Discrete.ext rfl)
          rw [hcZfst]; exact (hφpt Z qPW).symm
        have h2 : pt (yoneda.obj A) (((vSk.vcomp (liftF.vcomp θ)).app ⟨op Z⟩).toFunctor.obj cZ.fst) =
            pt (yoneda.obj A) (((tWs.vcomp (liftF.vcomp θ)).app ⟨op Z⟩).toFunctor.obj cZ.snd) :=
          hom_eq (yoneda.obj A) (((liftF.vcomp θ).app ⟨op Z⟩).toFunctor.map cZ.iso.hom)
        have hcomp_tF : Nonempty ((((tWs.vcomp liftF).app ⟨op Z⟩).toFunctor.obj cZ.snd) ≅
            ((tF.app ⟨op Z⟩).toFunctor.obj cZ.snd)) := by
          have hfst_iso : Nonempty ((((tWs.vcomp (liftF.vcomp fstF)).app ⟨op Z⟩).toFunctor.obj cZ.snd) ≅
              ((tD.app ⟨op Z⟩).toFunctor.obj cZ.snd)) := by
            let i1 := (mFFst.app ⟨op Z⟩).toNatTrans.app ((tWs.app ⟨op Z⟩).toFunctor.obj cZ.snd)
            let i2 := ((ok k).app ⟨op Z⟩).toFunctor.map
              ((mWsFst.app ⟨op Z⟩).toNatTrans.app cZ.snd)
            let i3 := (mO.app ⟨op Z⟩).toNatTrans.app cZ.snd
            haveI : ∀ t', IsGroupoid ↥((twoFibreProductStack (f i) (f j)).toSchPseudofunctor.obj t') := by
              rintro ⟨⟨S⟩⟩
              exact (twoFibreProductStack (f i) (f j)).isGroupoid S
            exact ⟨asIso (i1 ≫ i2 ≫ i3)⟩
          have hsnd_eq : pt (yoneda.obj B)
              ((((tWs.vcomp (liftF.vcomp sndF)).app ⟨op Z⟩).toFunctor.obj cZ.snd)) =
              pt (yoneda.obj B) (((tF.vcomp sndF).app ⟨op Z⟩).toFunctor.obj cZ.snd) := by
            have ha := hom_eq (yoneda.obj B)
              ((mFSnd.app ⟨op Z⟩).toNatTrans.app ((tWs.app ⟨op Z⟩).toFunctor.obj cZ.snd))
            have hb := modification_pointwise_iff.mp ⟨mWsSnd⟩ Z cZ.snd
            have hc := modification_pointwise_iff.mp hp1mod Z
              ((tP_hom.app ⟨op Z⟩).toFunctor.obj cZ.snd)
            calc pt (yoneda.obj B) (((tWs.vcomp (liftF.vcomp sndF)).app ⟨op Z⟩).toFunctor.obj cZ.snd)
                = pt (yoneda.obj W) (((tWs.vcomp sndWs).app ⟨op Z⟩).toFunctor.obj cZ.snd) ≫ ιW := ha
              _ = (pt (yoneda.obj T) cZ.snd ≫ tW) ≫ ιW := congrArg (· ≫ ιW) hb
              _ = pt (yoneda.obj T) cZ.snd ≫ (tP ≫ p1) := by rw [Category.assoc, ← htp]
              _ = (pt (yoneda.obj T) cZ.snd ≫ tP) ≫ p1 := (Category.assoc _ _ _).symm
              _ = pt (yoneda.obj B) (((tF.vcomp sndF).app ⟨op Z⟩).toFunctor.obj cZ.snd) := hc.symm
          obtain ⟨ef⟩ := hfst_iso
          have es : (((tWs.vcomp (liftF.vcomp sndF)).app ⟨op Z⟩).toFunctor.obj cZ.snd) ≅
              ((tF.vcomp sndF).app ⟨op Z⟩).toFunctor.obj cZ.snd :=
            eqToIso (congrArg ULift.up (Discrete.ext hsnd_eq))
          obtain ⟨efull, -⟩ := twoFibreProduct_exists_iso_of_components
            (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
            bform Z
            (((tWs.vcomp liftF).app ⟨op Z⟩).toFunctor.obj cZ.snd)
            ((tF.app ⟨op Z⟩).toFunctor.obj cZ.snd)
            ef es
            (⟨fun g₁ g₂ _ => by cases g₁; cases g₂; rfl,
              fun α => ⟨𝟙 _, by cases α; rfl⟩⟩)
          exact ⟨efull⟩
        obtain ⟨efull⟩ := hcomp_tF
        have h3 : pt (yoneda.obj A) (((tWs.vcomp (liftF.vcomp θ)).app ⟨op Z⟩).toFunctor.obj cZ.snd) =
            pt (yoneda.obj A) (((tF.vcomp θ).app ⟨op Z⟩).toFunctor.obj cZ.snd) :=
          hom_eq (yoneda.obj A) ((θ.app ⟨op Z⟩).toFunctor.map efull.hom)
        have h4 : pt (yoneda.obj A) (((tF.vcomp θ).app ⟨op Z⟩).toFunctor.obj cZ.snd) =
            p ≫ tP ≫ α := by
          have hm := modification_pointwise_iff.mp hαmod Z ((tP_hom.app ⟨op Z⟩).toFunctor.obj cZ.snd)
          have hpt_tP : pt (yoneda.obj P) ((tP_hom.app ⟨op Z⟩).toFunctor.obj cZ.snd) = p ≫ tP := by
            change pt (yoneda.obj T) cZ.snd ≫ tP = p ≫ tP
            rw [hp_pt]
          calc pt (yoneda.obj A) (((tF.vcomp θ).app ⟨op Z⟩).toFunctor.obj cZ.snd)
              = pt (yoneda.obj P) ((tP_hom.app ⟨op Z⟩).toFunctor.obj cZ.snd) ≫ α := hm
            _ = (p ≫ tP) ≫ α := by rw [hpt_tP]
            _ = p ≫ tP ≫ α := Category.assoc _ _ _
        exact h1.trans (h2.trans (h3.trans h4))
      apply fppf_cancel p hpFlat hpLfp hpSurj
      calc p ≫ tW ≫ eW_map = (p ≫ tW) ≫ eW_map := (Category.assoc _ _ _).symm
        _ = (qPW ≫ p1W) ≫ eW_map := by rw [hq_p1W]
        _ = qPW ≫ φW := by rw [Category.assoc, heW_fac]
        _ = p ≫ tP ≫ α := hq_φW
    · -- Uniqueness on `W`: pull back `vS` along `vSk ≫ liftF` to get `p1W ≫ eW' = φW`.
      intro eW' heW'
      apply heW_uniq
      obtain ⟨Rv, Z, εZ, p, hεp, -, hpFlat, hpLfp, hpSurj⟩ := hvS PW (vSk.vcomp liftF)
      set ξ : Rv.space.obj (op Z) := εZ.hom.app (op Z) (𝟙 Z)
      set cZ := Rv.objOf ξ
      set qP : Z ⟶ P := pt (yoneda.obj P) cZ.fst
      have hp_pt : pt (yoneda.obj PW) cZ.snd = p := by
        have h1 : Rv.toBase.app (op Z) ξ = p := by
          have h2 := congrArg (fun k' : yoneda.obj Z ⟶ yoneda.obj PW =>
            k'.app (op Z) (𝟙 Z)) hεp
          simpa [ξ] using h2
        exact (SpaceRep.toBase_app Rv (op Z) ξ).trans h1
      have hq_p1 : qP ≫ p1 = p ≫ p1W ≫ ιW := by
        have h1 := modification_pointwise_iff.mp hp1mod Z cZ.fst
        have h2 := hom_eq (yoneda.obj B) ((sndF.app ⟨op Z⟩).toFunctor.map cZ.iso.hom)
        have h3 := modification_pointwise_iff.mp hmodFSnd Z
          ((vSk.app ⟨op Z⟩).toFunctor.obj cZ.snd)
        have h4 := modification_pointwise_iff.mp hmodSkSnd Z cZ.snd
        calc qP ≫ p1 = pt (yoneda.obj B)
              (((vS.vcomp sndF).app ⟨op Z⟩).toFunctor.obj cZ.fst) := h1.symm
          _ = pt (yoneda.obj B)
              ((((vSk.vcomp liftF).vcomp sndF).app ⟨op Z⟩).toFunctor.obj cZ.snd) := h2
          _ = pt (yoneda.obj W)
              (((vSk.vcomp sndWs).app ⟨op Z⟩).toFunctor.obj cZ.snd) ≫ ιW := h3
          _ = (pt (yoneda.obj PW) cZ.snd ≫ p1W) ≫ ιW := congrArg (· ≫ ιW) h4
          _ = p ≫ p1W ≫ ιW := by rw [hp_pt, Category.assoc]
      have hq_α : qP ≫ α = p ≫ φW := by
        have h1 := modification_pointwise_iff.mp hαmod Z cZ.fst
        have h2 := hom_eq (yoneda.obj A) ((θ.app ⟨op Z⟩).toFunctor.map cZ.iso.hom)
        have h3 := hφpt Z p
        have hcZsnd : cZ.snd = ⟨⟨p⟩⟩ := congrArg ULift.up (Discrete.ext hp_pt)
        calc qP ≫ α = pt (yoneda.obj A)
              (((vS.vcomp θ).app ⟨op Z⟩).toFunctor.obj cZ.fst) := h1.symm
          _ = pt (yoneda.obj A)
              (((vSk.vcomp (liftF.vcomp θ)).app ⟨op Z⟩).toFunctor.obj cZ.snd) := h2
          _ = pt (yoneda.obj A)
              (((vSk.vcomp (liftF.vcomp θ)).app ⟨op Z⟩).toFunctor.obj ⟨⟨p⟩⟩) := by
              rw [hcZsnd]
          _ = p ≫ φW := h3
      apply fppf_cancel p hpFlat hpLfp hpSurj
      rw [← Category.assoc, heW' Z qP (p ≫ p1W) hq_p1, hq_α]
  -- Step 6: Build an affine open cover of `B` subordinate to `{b ⁻¹' (ek k).opensRange}`,
  -- glue the local factors `eW_map`, prove `p1 ≫ e = α` and uniqueness.
  have hcover_ex : ∀ x : B.carrier,
      ∃ (k : K) (V : B.Opens), IsAffineOpen V ∧ x ∈ V ∧ V ≤ b ⁻¹ᵁ (ek k).opensRange := by
    intro x
    obtain ⟨k, y, hy⟩ := hek_cov (b.base x)
    have hmem : x ∈ b ⁻¹ᵁ (ek k).opensRange := ⟨y, hy⟩
    obtain ⟨V, ⟨W', hW'aff, rfl⟩, hxV, hVle⟩ :=
      (Scheme.isBasis_affineOpens B).exists_subset_of_mem_open hmem
        (b ⁻¹ᵁ (ek k).opensRange).isOpen
    exact ⟨k, W', hW'aff, hxV, hVle⟩
  choose kx Vx hVx_aff hxVx hVx_le using hcover_ex
  let 𝒰 : B.OpenCover :=
    { I₀ := B.carrier
      X := fun x => (Vx x : Scheme.{u})
      f := fun x => (Vx x).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, fun x => inferInstance⟩
        exact ⟨x, ⟨x, hxVx x⟩, rfl⟩ }
  -- Local map `e_x : Vx x ⟶ A` on each open of the cover.
  have hlocal_x : ∀ x : B.carrier, ∃ ex : (Vx x : Scheme.{u}) ⟶ A,
      (∀ (T : Scheme.{u}) (tP : T ⟶ P) (tW : T ⟶ (Vx x : Scheme.{u})),
        tP ≫ p1 = tW ≫ (Vx x).ι → tW ≫ ex = tP ≫ α) ∧
      (∀ e' : (Vx x : Scheme.{u}) ⟶ A,
        (∀ (T : Scheme.{u}) (tP : T ⟶ P) (tW : T ⟶ (Vx x : Scheme.{u})),
          tP ≫ p1 = tW ≫ (Vx x).ι → tW ≫ e' = tP ≫ α) →
        e' = ex) := by
    intro x
    haveI : IsOpenImmersion (ek (kx x)) := hek_open (kx x)
    have hrange : Set.range ((Vx x).ι ≫ b).base ⊆ Set.range (ek (kx x)).base := by
      rintro _ ⟨z, rfl⟩
      exact hVx_le x z.property
    let eW : (Vx x : Scheme.{u}) ⟶ Uk (kx x) :=
      IsOpenImmersion.lift (ek (kx x)) ((Vx x).ι ≫ b) hrange
    have hcomm : eW ≫ ek (kx x) = (Vx x).ι ≫ b :=
      IsOpenImmersion.lift_fac (ek (kx x)) ((Vx x).ι ≫ b) hrange
    have hFlatW : Flat eW := by
      have : Etale (eW ≫ ek (kx x)) := by rw [hcomm]; infer_instance
      have : Etale eW := Etale.of_comp (f := eW) (ek (kx x))
      infer_instance
    exact hlocal_factor (kx x) (Vx x) (hVx_aff x) (Vx x).ι inferInstance eW hFlatW hcomm
  choose ex hex_compat hex_uniq using hlocal_x
  -- Overlap compatibility: glue `ex` using affine subcovers of `Vx x ×_B Vx y`.
  have hglue_compat : ∀ x y : B.carrier,
      pullback.fst (𝒰.f x) (𝒰.f y) ≫ ex x = pullback.snd (𝒰.f x) (𝒰.f y) ≫ ex y := by
    intro x y
    let Oxy : Scheme.{u} := pullback (Vx x).ι (Vx y).ι
    let fx : Oxy ⟶ (Vx x : Scheme.{u}) := pullback.fst (Vx x).ι (Vx y).ι
    let fy : Oxy ⟶ (Vx y : Scheme.{u}) := pullback.snd (Vx x).ι (Vx y).ι
    haveI : IsOpenImmersion fx := inferInstance
    haveI : IsOpenImmersion fy := inferInstance
    haveI : IsOpenImmersion (ek (kx x)) := hek_open (kx x)
    have hrange_x : Set.range ((Vx x).ι ≫ b).base ⊆ Set.range (ek (kx x)).base := by
      rintro _ ⟨z, rfl⟩
      exact hVx_le x z.property
    let eWx : (Vx x : Scheme.{u}) ⟶ Uk (kx x) :=
      IsOpenImmersion.lift (ek (kx x)) ((Vx x).ι ≫ b) hrange_x
    have hcomm_x : eWx ≫ ek (kx x) = (Vx x).ι ≫ b :=
      IsOpenImmersion.lift_fac (ek (kx x)) ((Vx x).ι ≫ b) hrange_x
    apply Scheme.Cover.hom_ext Oxy.affineCover
    intro z
    let Wz : Scheme.{u} := Oxy.affineCover.X z
    let jz : Wz ⟶ Oxy := Oxy.affineCover.f z
    have hιWz : jz ≫ fx ≫ (Vx x).ι = jz ≫ fy ≫ (Vx y).ι :=
      congrArg (jz ≫ ·) pullback.condition
    have hcomm_z : (jz ≫ fx ≫ eWx) ≫ ek (kx x) = (jz ≫ fx ≫ (Vx x).ι) ≫ b := by
      simp only [Category.assoc, hcomm_x]
    have hFlat_z : Flat (jz ≫ fx ≫ eWx) := by
      have : Etale ((jz ≫ fx ≫ eWx) ≫ ek (kx x)) := by rw [hcomm_z]; infer_instance
      have : Etale (jz ≫ fx ≫ eWx) := Etale.of_comp (f := jz ≫ fx ≫ eWx) (ek (kx x))
      infer_instance
    obtain ⟨ez, -, hez_uniq⟩ := hlocal_factor (kx x) Wz inferInstance
      (jz ≫ fx ≫ (Vx x).ι) inferInstance (jz ≫ fx ≫ eWx) hFlat_z hcomm_z
    have hx_eq : jz ≫ fx ≫ ex x = ez :=
      hez_uniq _ (fun T tP tW htp => by
        rw [← Category.assoc]
        exact hex_compat x T tP (tW ≫ jz ≫ fx) (by simpa [Category.assoc] using htp))
    have hy_eq : jz ≫ fy ≫ ex y = ez :=
      hez_uniq _ (fun T tP tW htp => by
        rw [← Category.assoc]
        exact hex_compat y T tP (tW ≫ jz ≫ fy) (by
          calc tP ≫ p1 = tW ≫ jz ≫ fx ≫ (Vx x).ι := htp
            _ = tW ≫ jz ≫ fy ≫ (Vx y).ι := congrArg (tW ≫ ·) hιWz
            _ = (tW ≫ jz ≫ fy) ≫ (Vx y).ι := by simp only [Category.assoc]))
    calc jz ≫ fx ≫ ex x = ez := hx_eq
      _ = jz ≫ fy ≫ ex y := hy_eq.symm
  let e : B ⟶ A := 𝒰.glueMorphisms ex hglue_compat
  have he_restrict : ∀ x : B.carrier, (Vx x).ι ≫ e = ex x :=
    fun x => 𝒰.ι_glueMorphisms ex hglue_compat x
  refine ⟨e, ?_, ?_⟩
  · -- Check `p1 ≫ e = α` on the open cover `P ×_B Vx x` of `P`.
    let 𝒰P : P.OpenCover := 𝒰.pullback₁ p1
    apply Scheme.Cover.hom_ext 𝒰P
    intro x
    change pullback.fst p1 (Vx x).ι ≫ p1 ≫ e = pullback.fst p1 (Vx x).ι ≫ α
    rw [← Category.assoc, pullback.condition, Category.assoc, he_restrict x]
    exact hex_compat x (pullback p1 (Vx x).ι) (pullback.fst p1 (Vx x).ι)
      (pullback.snd p1 (Vx x).ι) pullback.condition
  · -- Uniqueness: if `p1 ≫ e' = α`, then `(Vx x).ι ≫ e' = ex x = (Vx x).ι ≫ e`.
    intro e' he'
    apply Scheme.Cover.hom_ext 𝒰
    intro x
    rw [he_restrict x]
    exact hex_uniq x ((Vx x).ι ≫ e') (fun T tP tW htp => by
      calc tW ≫ (Vx x).ι ≫ e' = (tW ≫ (Vx x).ι) ≫ e' := (Category.assoc _ _ _).symm
        _ = (tP ≫ p1) ≫ e' := by rw [htp]
        _ = tP ≫ α := by rw [Category.assoc, he'])

end HodgeAtoms.Stack
