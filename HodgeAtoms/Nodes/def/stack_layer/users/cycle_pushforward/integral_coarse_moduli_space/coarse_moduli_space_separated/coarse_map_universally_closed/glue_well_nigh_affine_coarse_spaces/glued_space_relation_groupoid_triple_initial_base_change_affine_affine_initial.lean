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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_triple_initial_base_change_affine_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_triple_initial_base_change_affine_affine_initial_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_groupoid_data
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom.scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Affine-target initiality in the affine base change step: in the situation of the
relation-chart step, given the initial pairwise chart map for `(i, j)`, an affine scheme `B`
and an etale morphism `b : B -> M i j`, the second projection from the 2-fibre product of the
double chart and `B` over `M i j` to `B` is initial among morphisms from that fibre product to
affine schemes: every such morphism factors uniquely through it by a morphism of schemes. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_triple_initial_base_change_affine_affine_initial"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_affineInitial (X : StackInGroupoids.{u})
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
          (ψij.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) :
    ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (θ : StackInGroupoids.Hom
        (twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
          (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))
        (schemeStack A)),
      ∃! e : B ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e))) θ) := by
  classical
  intro A _hA θ
  obtain ⟨P, hP, p1, vS, hFalg, hvS, hp1mod⟩ :=
    glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_presentation
      X hX W hW V hV v hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj het hchar
      (b := b) _hB ψij _hψij_init
  have hvMap : IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        ((@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) :
          MorphismProperty Scheme.{u}) yoneda q) vS :=
    ⟨(schemeStack P).isGroupoid,
      (twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
        (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).isGroupoid,
      fun T t => by
        obtain ⟨R, Z, e, p, hcomm, hFin, hFlat, hLfp, hSurj⟩ := hvS T t
        exact ⟨R, ⟨Z, T, p, ⟨⟨⟨hFin, hFlat⟩, hLfp⟩, hSurj⟩,
          ⟨Arrow.isoMk e (Iso.refl _) (by simp [hcomm])⟩⟩⟩⟩
  haveI : IsAffine P := hP
  obtain ⟨Rrep, R, hR, ε, G, ht_id, hs_id, hsFin, hsFlat, hsLfp, hsSurj,
    htFin, htFlat, htLfp, htSurj⟩ :=
    wellNighAffine_groupoid_data _ hFalg P vS hvMap
  obtain ⟨α, hαmod⟩ := schemeStackStrongTrans_exists_yonedaMap (vS.vcomp θ)
  have scheme_ext : ∀ {S Z : Scheme.{u}} {f g : S ⟶ Z},
      (∀ (Y : Scheme.{u}) (u : Y ⟶ S), u ≫ f = u ≫ g) → f = g := by
    intro S Z f g h
    apply CategoryTheory.Functor.Faithful.map_injective (F := CategoryTheory.yoneda)
    ext Y u
    exact h Y.unop u
  have hInv : ∀ {Z : Scheme.{u}}
      {θ' : StackInGroupoids.Hom
        (twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
          (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))
        (schemeStack Z)}
      {α' : P ⟶ Z},
      Nonempty (Pseudofunctor.StrongTrans.Modification (vS.vcomp θ')
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map α'))) →
      G.source ≫ α' = G.target ≫ α' := by
    intro Z θ' α' hα'
    apply scheme_ext
    intro Y u
    let r := (ε.hom.app (op Y)) u
    have hfst_pt : pt (yoneda.obj P) (Rrep.objOf r).fst = u ≫ G.source := by
      have h1 : Rrep.toSource.app (op Y) r = u ≫ G.source := by
        have h := congrArg (fun β => β.app (op Y) u) hs_id
        simpa [r] using h
      exact h1
    have hsnd_pt : pt (yoneda.obj P) (Rrep.objOf r).snd = u ≫ G.target := by
      have h1 : Rrep.toBase.app (op Y) r = u ≫ G.target := by
        have h := congrArg (fun β => β.app (op Y) u) ht_id
        simpa [r] using h
      exact h1
    have h1 : pt (yoneda.obj Z) (((vS.vcomp θ').app ⟨op Y⟩).toFunctor.obj (Rrep.objOf r).fst)
        = (u ≫ G.source) ≫ α' := by
      have h := modification_pointwise_iff.mp hα' Y (Rrep.objOf r).fst
      change pt (yoneda.obj Z) (((vS.vcomp θ').app ⟨op Y⟩).toFunctor.obj (Rrep.objOf r).fst)
        = pt (yoneda.obj P) (Rrep.objOf r).fst ≫ α' at h
      rw [hfst_pt] at h
      exact h
    have h2 : pt (yoneda.obj Z) (((vS.vcomp θ').app ⟨op Y⟩).toFunctor.obj (Rrep.objOf r).snd)
        = (u ≫ G.target) ≫ α' := by
      have h := modification_pointwise_iff.mp hα' Y (Rrep.objOf r).snd
      change pt (yoneda.obj Z) (((vS.vcomp θ').app ⟨op Y⟩).toFunctor.obj (Rrep.objOf r).snd)
        = pt (yoneda.obj P) (Rrep.objOf r).snd ≫ α' at h
      rw [hsnd_pt] at h
      exact h
    have hmid : pt (yoneda.obj Z) (((vS.vcomp θ').app ⟨op Y⟩).toFunctor.obj (Rrep.objOf r).fst)
        = pt (yoneda.obj Z) (((vS.vcomp θ').app ⟨op Y⟩).toFunctor.obj (Rrep.objOf r).snd) :=
      Pseudofunctor.ofPresheaf.eq_of_hom
        (((θ').app ⟨op Y⟩).toFunctor.map (Rrep.objOf r).iso.hom)
    rw [← Category.assoc u G.source α', ← Category.assoc u G.target α', ← h1, ← h2]
    exact hmid
  obtain ⟨e, he, huniq⟩ :=
    glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_affineInitial_descent
      X hX W hW V hV v hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj het hchar
      _hB _hb ψij _hψij_init P hP p1 vS hFalg hvS hp1mod Rrep R hR ε G
      ht_id hs_id hsFin hsFlat hsLfp hsSurj htFin htFlat htLfp htSurj A _hA α (hInv hαmod)
  refine ⟨e, ?_, ?_⟩
  · apply modification_pointwise_iff.mpr
    intro T x
    have hpt : pt (yoneda.obj B)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
            ⟨op T⟩).toFunctor.obj x) ≫ e =
        pt (yoneda.obj A) ((θ.app ⟨op T⟩).toFunctor.obj x) := by
      obtain ⟨Rx, Zc, exc, p, hp_eq, hpFin, hpFlat, hpLfp, hpSurj⟩ :=
        hvS T (pointTrans _ T x)
      let a : Zc ⟶ P := (exc.hom ≫ Rx.toSource).app (op Zc) (𝟙 Zc)
      have ha_eq : yoneda.map a = exc.hom ≫ Rx.toSource := by
        apply CategoryTheory.NatTrans.ext
        ext Y g
        have hnat := (exc.hom ≫ Rx.toSource).naturality (op g)
        have h1 := congrArg (fun h => h (𝟙 Zc)) hnat
        show g ≫ ((exc.hom ≫ Rx.toSource).app (op Zc) (𝟙 Zc)) = _
        simpa using h1.symm
      let r := (exc.hom.app (op Zc)) (𝟙 Zc)
      have ha_pt : pt (yoneda.obj P) (Rx.objOf r).fst = a := by
        have h1 : Rx.toSource.app (op Zc) r = a := by
          have h := congrArg (fun β => β.app (op Zc) (𝟙 Zc)) ha_eq
          simpa [r, a] using h.symm
        exact h1
      have hp_pt : pt (yoneda.obj T) (Rx.objOf r).snd = p := by
        have h1 : Rx.toBase.app (op Zc) r = p := by
          have h := congrArg (fun β => β.app (op Zc) (𝟙 Zc)) hp_eq
          simpa [r] using h
        exact h1
      have hy : (((pointTrans _ T x).app ⟨op Zc⟩).toFunctor.obj (Rx.objOf r).snd)
          = (((twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
            (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x) := by
        show (((twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
            (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).toSchPseudofunctor.map (pt (yoneda.obj T) (Rx.objOf r).snd).op.toLoc).toFunctor.obj x) = _
        rw [hp_pt]
      have hBsnd : pt (yoneda.obj B)
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
              (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
              ⟨op Zc⟩).toFunctor.obj
              (((pointTrans _ T x).app ⟨op Zc⟩).toFunctor.obj (Rx.objOf r).snd)) =
          a ≫ p1 := by
        have h1 : pt (yoneda.obj B)
              (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
                (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
                ⟨op Zc⟩).toFunctor.obj
                (((pointTrans _ T x).app ⟨op Zc⟩).toFunctor.obj (Rx.objOf r).snd)) =
            pt (yoneda.obj B)
              (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
                (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
                ⟨op Zc⟩).toFunctor.obj
                ((vS.app ⟨op Zc⟩).toFunctor.obj (Rx.objOf r).fst)) :=
          (Pseudofunctor.ofPresheaf.eq_of_hom
            ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
              (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
              ⟨op Zc⟩).toFunctor.map (Rx.objOf r).iso.hom))).symm
        have h2 : pt (yoneda.obj B)
              (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
                (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
                ⟨op Zc⟩).toFunctor.obj
                ((vS.app ⟨op Zc⟩).toFunctor.obj (Rx.objOf r).fst)) =
            a ≫ p1 := by
          have h := modification_pointwise_iff.mp hp1mod Zc (Rx.objOf r).fst
          change pt (yoneda.obj B)
              (((vS.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
                (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))).app
                ⟨op Zc⟩).toFunctor.obj (Rx.objOf r).fst) =
            pt (yoneda.obj P) (Rx.objOf r).fst ≫ p1 at h
          rw [ha_pt] at h
          exact h
        exact h1.trans h2
      have hAθ : pt (yoneda.obj A)
            ((θ.app ⟨op Zc⟩).toFunctor.obj
              (((pointTrans _ T x).app ⟨op Zc⟩).toFunctor.obj (Rx.objOf r).snd)) =
          a ≫ α := by
        have h1 : pt (yoneda.obj A)
              ((θ.app ⟨op Zc⟩).toFunctor.obj
                (((pointTrans _ T x).app ⟨op Zc⟩).toFunctor.obj (Rx.objOf r).snd)) =
            pt (yoneda.obj A)
              ((θ.app ⟨op Zc⟩).toFunctor.obj
                ((vS.app ⟨op Zc⟩).toFunctor.obj (Rx.objOf r).fst)) :=
          (Pseudofunctor.ofPresheaf.eq_of_hom
            (((θ.app ⟨op Zc⟩).toFunctor.map (Rx.objOf r).iso.hom))).symm
        have h2 : pt (yoneda.obj A)
              ((θ.app ⟨op Zc⟩).toFunctor.obj
                ((vS.app ⟨op Zc⟩).toFunctor.obj (Rx.objOf r).fst)) =
            a ≫ α := by
          have h := modification_pointwise_iff.mp hαmod Zc (Rx.objOf r).fst
          change pt (yoneda.obj A)
              (((vS.vcomp θ).app ⟨op Zc⟩).toFunctor.obj (Rx.objOf r).fst) =
            pt (yoneda.obj P) (Rx.objOf r).fst ≫ α at h
          rw [ha_pt] at h
          exact h
        exact h1.trans h2
      rw [hy] at hBsnd hAθ
      have hxB : pt (yoneda.obj B)
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
              (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
              ⟨op Zc⟩).toFunctor.obj
              (((twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
                (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) =
          p ≫ pt (yoneda.obj B)
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
              (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
              ⟨op T⟩).toFunctor.obj x) :=
        Pseudofunctor.ofPresheaf.eq_of_hom
          ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).naturality
            p.op.toLoc).hom.toNatTrans.app x))
      have hxA : pt (yoneda.obj A)
            ((θ.app ⟨op Zc⟩).toFunctor.obj
              (((twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
                (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)) =
          p ≫ pt (yoneda.obj A) ((θ.app ⟨op T⟩).toFunctor.obj x) :=
        Pseudofunctor.ofPresheaf.eq_of_hom
          (((θ.naturality p.op.toLoc).hom.toNatTrans.app x))
      have hEq : p ≫ (pt (yoneda.obj B)
              (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
                (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
                ⟨op T⟩).toFunctor.obj x) ≫ e) =
          p ≫ pt (yoneda.obj A) ((θ.app ⟨op T⟩).toFunctor.obj x) := by
        calc p ≫ (pt (yoneda.obj B)
                (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
                  (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
                  ⟨op T⟩).toFunctor.obj x) ≫ e)
            = (p ≫ pt (yoneda.obj B)
                (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
                  (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
                  ⟨op T⟩).toFunctor.obj x)) ≫ e := (Category.assoc _ _ _).symm
          _ = (a ≫ p1) ≫ e := by rw [← hxB, hBsnd]
          _ = a ≫ (p1 ≫ e) := Category.assoc _ _ _
          _ = a ≫ α := by rw [he]
          _ = p ≫ pt (yoneda.obj A) ((θ.app ⟨op T⟩).toFunctor.obj x) := by
              rw [← hxA, hAθ]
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
    exact hpt
  · intro e' he'
    apply huniq
    apply scheme_ext
    intro Y u
    let Uobj : (schemeStack P).toSchPseudofunctor.obj ⟨op Y⟩ :=
      ULift.up (Discrete.mk u)
    have hptU : pt (yoneda.obj P) Uobj = u := rfl
    have h1 : pt (yoneda.obj B)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
            ⟨op Y⟩).toFunctor.obj ((vS.app ⟨op Y⟩).toFunctor.obj Uobj)) =
        u ≫ p1 := by
      have h := modification_pointwise_iff.mp hp1mod Y Uobj
      change pt (yoneda.obj B)
          (((vS.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))).app
            ⟨op Y⟩).toFunctor.obj Uobj) =
        pt (yoneda.obj P) Uobj ≫ p1 at h
      rw [hptU] at h
      exact h
    have h2 : pt (yoneda.obj A)
          ((θ.app ⟨op Y⟩).toFunctor.obj ((vS.app ⟨op Y⟩).toFunctor.obj Uobj)) =
        u ≫ α := by
      have h := modification_pointwise_iff.mp hαmod Y Uobj
      change pt (yoneda.obj A)
          (((vS.vcomp θ).app ⟨op Y⟩).toFunctor.obj Uobj) =
        pt (yoneda.obj P) Uobj ≫ α at h
      rw [hptU] at h
      exact h
    have h3 : pt (yoneda.obj B)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
            ⟨op Y⟩).toFunctor.obj ((vS.app ⟨op Y⟩).toFunctor.obj Uobj)) ≫ e' =
        pt (yoneda.obj A)
          ((θ.app ⟨op Y⟩).toFunctor.obj ((vS.app ⟨op Y⟩).toFunctor.obj Uobj)) := by
      have h := modification_pointwise_iff.mp he' Y ((vS.app ⟨op Y⟩).toFunctor.obj Uobj)
      change pt (yoneda.obj B)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
            ⟨op Y⟩).toFunctor.obj ((vS.app ⟨op Y⟩).toFunctor.obj Uobj)) ≫ e' =
        pt (yoneda.obj A)
          ((θ.app ⟨op Y⟩).toFunctor.obj ((vS.app ⟨op Y⟩).toFunctor.obj Uobj)) at h
      exact h
    calc u ≫ (p1 ≫ e') = (u ≫ p1) ≫ e' := (Category.assoc _ _ _).symm
      _ = pt (yoneda.obj B)
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
              (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
              ⟨op Y⟩).toFunctor.obj ((vS.app ⟨op Y⟩).toFunctor.obj Uobj)) ≫ e' := by
          rw [h1]
      _ = pt (yoneda.obj A)
            ((θ.app ⟨op Y⟩).toFunctor.obj ((vS.app ⟨op Y⟩).toFunctor.obj Uobj)) := h3
      _ = u ≫ α := h2

end HodgeAtoms.Stack
