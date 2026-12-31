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
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom.scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_affines
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_triple_initial_base_change_affine_affine_initial_descent_sections_affine_initial_chart_factor

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u


/-- Invariant-spectrum isomorphism in the affine base change step:
in the situation of the relation-chart step, given the pulled-back presentation
`vS : h_P ->` the 2-fibre product of the double chart and `B` over `M i j` with
`p1 : P -> B` and an affine relation groupoid `G` for `vS`, `B` is the spectrum of the
`G`-invariant global functions on `P`. The second projection is not claimed initial among
all affine targets; that statement is the ancestor
`glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_affineInitial`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_triple_initial_base_change_affine_affine_initial_descent_sections_affine_initial"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_affineInitial_descent_sections_affineInitial (X : StackInGroupoids.{u})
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
    ∃ d : B ⟶ Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)),
      IsIso d ∧
      p1 ≫ d = P.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
        (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom))) := by
  classical
  haveI : IsAffine B := _hB
  haveI : IsAffine P := hP
  haveI : IsAffine R := hR
  have hvS_isRep : IsRepresentableWith
      (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor)
      (G := (twoFibreProductStack
        (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
        (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from
          HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).toSchPseudofunctor) vS :=
    ⟨(schemeStack P).isGroupoid,
      (twoFibreProductStack
        (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
        (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from
          HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).isGroupoid,
      fun T t => by
        obtain ⟨R, Z, e, p, hcomm, hFin, hFlat, hLfp, hSurj⟩ := hvS T t
        exact ⟨R, Z, e, p, hcomm, hFin, hFlat, hLfp, hSurj⟩⟩
  have scheme_ext : ∀ {S Z : Scheme.{u}} {f g : S ⟶ Z},
      (∀ (Y : Scheme.{u}) (u : Y ⟶ S), u ≫ f = u ≫ g) → f = g := by
    intro S Z f g h
    apply CategoryTheory.Functor.Faithful.map_injective (F := CategoryTheory.yoneda)
    ext Y u
    exact h Y.unop u
  have haff_snd : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (θ : StackInGroupoids.Hom
        (twoFibreProductStack (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
          (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))
        (schemeStack A)),
      ∃! e : B ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e))) θ) := by
    intro A _hA θ
    obtain ⟨α, hαmod⟩ := schemeStackStrongTrans_exists_yonedaMap (vS.vcomp θ)
    obtain ⟨e, he, huniq⟩ :=
      glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_baseChange_affine_affineInitial_descent_sections_affineInitial_chartFactor
        X hX W hW V hV v hv f hf_et hf_sep hf_stab U hU w hw_init M mi mj het hchar
        _hB _hb ψij _hψij_init P hP p1 vS hFalg hvS hp1mod Rrep R hR ε G
        ht_id hs_id hsFin hsFlat hsLfp hsSurj htFin htFlat htLfp htSurj A _hA θ α hαmod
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
  have hq0π : (P.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
        (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))) =
      G.source.affineCoequalizerπ G.target := by
    rw [Scheme.Hom.affineCoequalizerπ_def]
    simp only [Scheme.isoSpec_hom, Subring.subtype]
  obtain ⟨w0, hmod0, haff0⟩ :=
    wellNighAffine_coarse_among_affines
      (twoFibreProductStack
        (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
        (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from
          HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))
      hFalg P hP vS hvS_isRep Rrep R ε G.source G.target G.unit
      ht_id hs_id G.unit_source G.unit_target hR hsFin hsFlat hsLfp hsSurj
      htFin htFlat htLfp htSurj
      (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))
      (P.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
        (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom))))
      rfl (by
        change _ ≫ 𝟙 _ = _
        rw [Category.comp_id]
        exact hq0π)
  obtain ⟨d, hdmod, hduniq⟩ := haff_snd (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))
    (inferInstanceAs (IsAffine (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))) w0
  obtain ⟨e0, he0mod, he0uniq⟩ := haff0 B inferInstance
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
      (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))
  have hpt_d : ∀ (T : Scheme.{u})
      (x : (twoFibreProductStack
        (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
        (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from
          HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj B)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
            ⟨op T⟩).toFunctor.obj x) ≫ d =
        pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
          ((w0.app ⟨op T⟩).toFunctor.obj x) :=
    fun T x => modification_pointwise_iff.mp hdmod T x
  have hpt_e0 : ∀ (T : Scheme.{u})
      (x : (twoFibreProductStack
        (show StackInGroupoids.Hom (twoFibreProductStack (f i) (f j)) (schemeStack (M i j)) from ψij)
        (show StackInGroupoids.Hom (schemeStack B) (schemeStack (M i j)) from
          HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
          ((w0.app ⟨op T⟩).toFunctor.obj x) ≫ e0 =
        pt (yoneda.obj B)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
            ⟨op T⟩).toFunctor.obj x) :=
    fun T x => modification_pointwise_iff.mp he0mod T x
  have hmod_idB : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 B))))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))) := by
    apply modification_pointwise_iff.mpr
    intro T x
    show pt (yoneda.obj B)
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
          ⟨op T⟩).toFunctor.obj x) ≫ 𝟙 B =
      pt (yoneda.obj B)
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
          ⟨op T⟩).toFunctor.obj x)
    simp
  have hmod_d0e0 : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (d ≫ e0))))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))) := by
    apply modification_pointwise_iff.mpr
    intro T x
    show pt (yoneda.obj B)
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
          ⟨op T⟩).toFunctor.obj x) ≫ (d ≫ e0) =
      pt (yoneda.obj B)
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
          ⟨op T⟩).toFunctor.obj x)
    rw [← Category.assoc, hpt_d T x]
    exact hpt_e0 T x
  obtain ⟨dB, _hdBmod, hdBuniq⟩ := haff_snd B inferInstance
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
      (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))
  have hd0e0 : d ≫ e0 = 𝟙 B :=
    (hdBuniq _ hmod_d0e0).trans (hdBuniq _ hmod_idB).symm
  have hmod_idU0 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))))) w0) := by
    apply modification_pointwise_iff.mpr
    intro T x
    show pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
        ((w0.app ⟨op T⟩).toFunctor.obj x) ≫ 𝟙 (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))) =
      pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
        ((w0.app ⟨op T⟩).toFunctor.obj x)
    simp
  have hmod_e0d0 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (e0 ≫ d)))) w0) := by
    apply modification_pointwise_iff.mpr
    intro T x
    show pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
        ((w0.app ⟨op T⟩).toFunctor.obj x) ≫ (e0 ≫ d) =
      pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
        ((w0.app ⟨op T⟩).toFunctor.obj x)
    rw [← Category.assoc, hpt_e0 T x]
    exact hpt_d T x
  obtain ⟨dU, _hdUmod, hdUuniq⟩ := haff0
    (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))) inferInstance w0
  have he0d0 : e0 ≫ d = 𝟙 (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))) :=
    (hdUuniq _ hmod_e0d0).trans (hdUuniq _ hmod_idU0).symm
  have htri : p1 ≫ d = P.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom))) := by
    let Uobj : (schemeStack P).toSchPseudofunctor.obj ⟨op P⟩ :=
      ULift.up (Discrete.mk (𝟙 P))
    have hptU : pt (yoneda.obj P) Uobj = 𝟙 P := rfl
    have h1 : pt (yoneda.obj B)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom)).app
            ⟨op P⟩).toFunctor.obj ((vS.app ⟨op P⟩).toFunctor.obj Uobj)) = p1 := by
      have h := modification_pointwise_iff.mp hp1mod P Uobj
      change pt (yoneda.obj B)
          (((vS.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ψij
            (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map b).hom))).app
            ⟨op P⟩).toFunctor.obj Uobj) =
        pt (yoneda.obj P) Uobj ≫ p1 at h
      rw [hptU, Category.id_comp] at h
      exact h
    have h2 : pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
          ((w0.app ⟨op P⟩).toFunctor.obj ((vS.app ⟨op P⟩).toFunctor.obj Uobj)) =
        P.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
          (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom))) := by
      have h := modification_pointwise_iff.mp hmod0 P Uobj
      change pt (yoneda.obj (Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))))
          (((vS.vcomp w0).app ⟨op P⟩).toFunctor.obj Uobj) =
        pt (yoneda.obj P) Uobj ≫ (P.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
          (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))) at h
      rw [hptU, Category.id_comp] at h
      exact h
    have h3 := hpt_d P ((vS.app ⟨op P⟩).toFunctor.obj Uobj)
    rw [h1, h2] at h3
    exact h3
  refine ⟨d, ⟨e0, hd0e0, he0d0⟩, ?_⟩
  exact htri

end HodgeAtoms.Stack
