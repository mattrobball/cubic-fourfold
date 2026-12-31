module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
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
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import Mathlib.AlgebraicGeometry.Morphisms.Flat

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The forward representing step for the pairwise overlap coarse scheme: given the
atlas and the open overlap schemes `V i j` with their epi covers `q i j`, if the
given object of `O i` over `T` and a morphism to `U j` come from a common object of
the double chart, then `T` maps to `V i j` over `U i` and `U j`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_pair_rep_forward"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairRepForward
    (X W' W'' : StackInGroupoids.{u})
    (f' : StackInGroupoids.Hom W' X) (f'' : StackInGroupoids.Hom W'' X)
    (S : Scheme.{u})
    (s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack f' f''))
    (hsrep : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep s t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (K : Type u) (A : K → Scheme.{u}) (hA : ∀ k, IsAffine (A k)) (ι : ∀ k, A k ⟶ S)
    (hιopen : ∀ k, IsOpenImmersion (ι k))
    (hιcov : ∀ x : S.carrier, ∃ k, ∃ y : (A k).carrier, (ι k).base y = x)
    (hsat : ∀ k (T : Scheme.{u}) (u₁ u₂ : T ⟶ S),
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ A k, w ≫ ι k = u₁) ↔ ∃ w : T ⟶ A k, w ≫ ι k = u₂))
    (O : K → StackInGroupoids.{u})
    (o : ∀ k, StackInGroupoids.Hom (O k) (twoFibreProductStack f' f''))
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k))
    (hcart : ∀ k, HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S) (a k)
      (ofPresheafHom (yoneda.map (ι k))) (o k) s)
    (hopen : ∀ k (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep (o k) t) (Z : Scheme.{u})
        (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p)
    (hfin : ∀ k (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (O k)),
      ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u})
        (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : K → Scheme.{u})
    (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (U k)))
    (hwinit : ∀ k (A' : AlgSpace.{u})
      (h : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj (U k) ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (P : K → K → Scheme.{u}) (πi : ∀ i j, P i j ⟶ A i) (πj : ∀ i j, P i j ⟶ A j)
    (qq : ∀ k, A k ⟶ U k)
    (hqq : ∀ k, pt (yoneda.obj (U k))
        (((w k).app ⟨op (A k)⟩).toFunctor.obj
          (((a k).app ⟨op (A k)⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (A k)))))) = qq k)
    (hfac : ∀ i j, πi i j ≫ ι i = πj i j ≫ ι j)
    (huniv : ∀ i j (T : Scheme.{u}) (ti : T ⟶ A i) (tj : T ⟶ A j),
      ti ≫ ι i = tj ≫ ι j →
      ∃! u : T ⟶ P i j, u ≫ πi i j = ti ∧ u ≫ πj i j = tj)
    (hatlas : ∀ i j, ∃ (zi : (O i).toSchPseudofunctor.obj ⟨op (P i j)⟩)
      (zj : (O j).toSchPseudofunctor.obj ⟨op (P i j)⟩)
      (_e : ((o i).app ⟨op (P i j)⟩).toFunctor.obj zi ≅
        ((o j).app ⟨op (P i j)⟩).toFunctor.obj zj),
      pt (yoneda.obj (U i)) (((w i).app ⟨op (P i j)⟩).toFunctor.obj zi) =
        πi i j ≫ qq i ∧
      pt (yoneda.obj (U j)) (((w j).app ⟨op (P i j)⟩).toFunctor.obj zj) =
        πj i j ≫ qq j ∧
      zi = ((a i).app ⟨op (P i j)⟩).toFunctor.obj
        (ULift.up (Discrete.mk (πi i j))) ∧
      zj = ((a j).app ⟨op (P i j)⟩).toFunctor.obj
        (ULift.up (Discrete.mk (πj i j))))
    (V : K → K → Scheme.{u})
    (f : ∀ i j, V i j ⟶ U i) (g : ∀ i j, V i j ⟶ U j)
    (q : ∀ i j, P i j ⟶ V i j)
    (hVopen : ∀ i j, IsOpenImmersion (f i j) ∧ IsOpenImmersion (g i j))
    (hq : ∀ i j, Surjective (q i j) ∧
      (∀ x, Function.Injective ((q i j).stalkMap x)) ∧
      q i j ≫ f i j = πi i j ≫ qq i ∧ q i j ≫ g i j = πj i j ≫ qq j) :
    ∀ (i j : K) (T : Scheme.{u}) (zᵢ : (O i).toSchPseudofunctor.obj ⟨op T⟩)
        (uⱼ : T ⟶ U j),
        (∃ (zⱼ : (O j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((o i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((o j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) →
        ∃ v : T ⟶ V i j,
          v ≫ f i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ∧
          v ≫ g i j = uⱼ := by
  -- Pulling an object back along a scheme map pulls its coarse point back.
  have hpt_pull : ∀ {F : StackInGroupoids.{u}} {U' : Scheme.{u}}
      (η : StackInGroupoids.Hom F (schemeStack U')) (T' Z' : Scheme.{u}) (p' : Z' ⟶ T')
      (x : F.toSchPseudofunctor.obj ⟨op T'⟩),
      pt (yoneda.obj U') (((η.app ⟨op Z'⟩).toFunctor.obj
        (((F.toSchPseudofunctor.map p'.op.toLoc).toFunctor.obj x)))) =
      p' ≫ pt (yoneda.obj U') (((η.app ⟨op T'⟩).toFunctor.obj x)) := by
    intro F U' η T' Z' p' x
    have hNat : ((η.app ⟨op Z'⟩).toFunctor.obj
          (((F.toSchPseudofunctor.map p'.op.toLoc).toFunctor.obj x))) ≅
        (((schemeStack U').toSchPseudofunctor.map p'.op.toLoc).toFunctor.obj
          (((η.app ⟨op T'⟩).toFunctor.obj x))) :=
      (Cat.Hom.toNatIso (η.naturality p'.op.toLoc)).app x
    have hG : ((schemeStack U').toSchPseudofunctor.map p'.op.toLoc).toFunctor.obj
          (((η.app ⟨op T'⟩).toFunctor.obj x)) =
        ULift.up (Discrete.mk
          (p' ≫ pt (yoneda.obj U') (((η.app ⟨op T'⟩).toFunctor.obj x)))) := by
      apply ULift.ext
      apply CategoryTheory.Discrete.ext
      show (yoneda.obj U').map (Opposite.op p')
          (pt (yoneda.obj U') (((η.app ⟨op T'⟩).toFunctor.obj x))) =
        p' ≫ pt (yoneda.obj U') (((η.app ⟨op T'⟩).toFunctor.obj x))
      simp
    rw [hG] at hNat
    exact hom_eq (yoneda.obj U') hNat.hom
  -- The coarse point of an atlas object over a map `t' : T' ⟶ A k` is `t' ≫ qq k`.
  have hpt_a : ∀ (k : K) (T' : Scheme.{u}) (t' : T' ⟶ A k),
      pt (yoneda.obj (U k))
          ((((a k).vcomp (w k)).app ⟨op T'⟩).toFunctor.obj
            (ULift.up (Discrete.mk t'))) =
        t' ≫ qq k := by
    intro k T' t'
    let eta := (a k).vcomp (w k)
    let phi : T' ⟶ U k := t' ≫ qq k
    have hNat : ((eta.app ⟨op T'⟩).toFunctor.obj
          (((schemeStack (A k)).toSchPseudofunctor.map t'.op.toLoc).toFunctor.obj
            (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op (A k)⟩ from
              ULift.up (Discrete.mk (𝟙 (A k)))))) ≅
        (((schemeStack (U k)).toSchPseudofunctor.map t'.op.toLoc).toFunctor.obj
          ((eta.app ⟨op (A k)⟩).toFunctor.obj
            (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op (A k)⟩ from
              ULift.up (Discrete.mk (𝟙 (A k)))))) :=
      (Cat.Hom.toNatIso (eta.naturality t'.op.toLoc)).app _
    have hF : ((schemeStack (A k)).toSchPseudofunctor.map t'.op.toLoc).toFunctor.obj
          (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op (A k)⟩ from
            ULift.up (Discrete.mk (𝟙 (A k)))) =
        (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op T'⟩ from
          ULift.up (Discrete.mk t')) := by
      apply ULift.ext
      apply CategoryTheory.Discrete.ext
      show (yoneda.obj (A k)).map (Opposite.op t') (𝟙 (A k)) = t'
      simp
    have hG : ((schemeStack (U k)).toSchPseudofunctor.map t'.op.toLoc).toFunctor.obj
          ((eta.app ⟨op (A k)⟩).toFunctor.obj
            (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op (A k)⟩ from
              ULift.up (Discrete.mk (𝟙 (A k))))) =
        (show (schemeStack (U k)).toSchPseudofunctor.obj ⟨op T'⟩ from
          ULift.up (Discrete.mk phi)) := by
      apply ULift.ext
      apply CategoryTheory.Discrete.ext
      show (yoneda.obj (U k)).map (Opposite.op t')
          (pt (yoneda.obj (U k))
            ((eta.app ⟨op (A k)⟩).toFunctor.obj
              (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op (A k)⟩ from
                ULift.up (Discrete.mk (𝟙 (A k)))))) = phi
      show (yoneda.obj (U k)).map (Opposite.op t')
          (pt (yoneda.obj (U k))
            ((eta.app ⟨op (A k)⟩).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 (A k)))))) = t' ≫ qq k
      rw [← hqq k]
      simp only [CategoryTheory.yoneda_map_app]
      rfl
    rw [hF, hG] at hNat
    exact hom_eq (yoneda.obj (U k)) hNat.hom
  intro i j T zᵢ uⱼ
  rintro ⟨zⱼ, e, huⱼ⟩
  let tjTrans : StackInGroupoids.Hom (schemeStack T) (O j) :=
    pointTrans (O j).toSchPseudofunctor T zⱼ
  obtain ⟨Rj, Z, eZ, p, hpe, hpfin, hpflat, hplfp, hpsurj⟩ := hfin j T tjTrans
  haveI := hpflat
  haveI := hpsurj
  let xZ : Rj.space.obj (op Z) := eZ.hom.app (op Z) (𝟙 Z)
  let c := Rj.objOf xZ
  let tj : Z ⟶ A j := pt (yoneda.obj (A j)) c.fst
  have hfst : c.fst = ULift.up (Discrete.mk tj) := by
    apply ULift.ext
    apply CategoryTheory.Discrete.ext
    rfl
  have hsndpt : pt (yoneda.obj T) c.snd = p := by
    have happ : Rj.toBase.app (op Z) xZ = p := by
      show Rj.toBase.app (op Z) (eZ.hom.app (op Z) (𝟙 Z)) = p
      have hp' : p = (yoneda.map p).app (op Z) (𝟙 Z) := by simp
      rw [hp', ← hpe]
      simp
    rw [Rj.toBase_app] at happ
    exact happ
  have hsnd : c.snd = ULift.up (Discrete.mk p) := by
    apply ULift.ext
    apply CategoryTheory.Discrete.ext
    exact hsndpt
  let zⱼZ : (O j).toSchPseudofunctor.obj ⟨op Z⟩ :=
    ((O j).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj zⱼ
  let zᵢZ : (O i).toSchPseudofunctor.obj ⟨op Z⟩ :=
    ((O i).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj zᵢ
  have htrans : ((tjTrans.app ⟨op Z⟩).toFunctor.obj (ULift.up (Discrete.mk p))) = zⱼZ :=
    rfl
  have ciso : ((a j).app ⟨op Z⟩).toFunctor.obj (ULift.up (Discrete.mk tj)) ≅ zⱼZ := by
    rw [← htrans, ← hsnd, ← hfst]
    exact c.iso
  have e_pull : ((o i).app ⟨op Z⟩).toFunctor.obj zᵢZ ≅
      ((o j).app ⟨op Z⟩).toFunctor.obj zⱼZ := by
    have hnat_i := (Cat.Hom.toNatIso ((o i).naturality p.op.toLoc)).app zᵢ
    have hnat_j := (Cat.Hom.toNatIso ((o j).naturality p.op.toLoc)).app zⱼ
    have hmap := ((twoFibreProductStack f' f'').toSchPseudofunctor.map p.op.toLoc).toFunctor.mapIso e
    exact hnat_i ≪≫ hmap ≪≫ hnat_j.symm
  obtain ⟨cellj, -⟩ := (hcart j).exists_lift_isEquivalence
  let isoj : ((o j).app ⟨op Z⟩).toFunctor.obj
        (((a j).app ⟨op Z⟩).toFunctor.obj (ULift.up (Discrete.mk tj))) ≅
      ((s).app ⟨op Z⟩).toFunctor.obj (ULift.up (Discrete.mk (tj ≫ ι j))) :=
    { hom := (cellj.hom.as.app ⟨op Z⟩).toNatTrans.app (ULift.up (Discrete.mk tj))
      inv := (cellj.inv.as.app ⟨op Z⟩).toNatTrans.app (ULift.up (Discrete.mk tj))
      hom_inv_id := congrArg
        (fun m => (m.as.app ⟨op Z⟩).toNatTrans.app (ULift.up (Discrete.mk tj)))
        cellj.hom_inv_id
      inv_hom_id := congrArg
        (fun m => (m.as.app ⟨op Z⟩).toNatTrans.app (ULift.up (Discrete.mk tj)))
        cellj.inv_hom_id }
  let αi : ((o i).app ⟨op Z⟩).toFunctor.obj zᵢZ ≅
      ((s).app ⟨op Z⟩).toFunctor.obj (ULift.up (Discrete.mk (tj ≫ ι j))) :=
    e_pull ≪≫ ((o j).app ⟨op Z⟩).toFunctor.mapIso ciso.symm ≪≫ isoj
  obtain ⟨celli, hcelli⟩ := (hcart i).exists_lift_isEquivalence
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (o i) s (a i)
    (ofPresheafHom (yoneda.map (ι i))) celli
  haveI : ((L.app ⟨op Z⟩).toFunctor).IsEquivalence := hcelli (op Z)
  haveI : ((L.app ⟨op Z⟩).toFunctor).EssSurj := Functor.IsEquivalence.essSurj
  let pairZ : CategoricalPullback ((o i).app ⟨op Z⟩).toFunctor
      ((s).app ⟨op Z⟩).toFunctor :=
    ⟨zᵢZ, ULift.up (Discrete.mk (tj ≫ ι j)), αi⟩
  obtain ⟨ti_obj, ⟨isoL⟩⟩ :=
    CategoryTheory.Functor.EssSurj.mem_essImage ((L.app ⟨op Z⟩).toFunctor) pairZ
  let ti : Z ⟶ A i := pt (yoneda.obj (A i)) ti_obj
  have hti_obj : ti_obj = ULift.up (Discrete.mk ti) := by
    apply ULift.ext
    apply CategoryTheory.Discrete.ext
    rfl
  have hfstL : ((L.app ⟨op Z⟩).toFunctor.obj ti_obj).fst =
      ((a i).app ⟨op Z⟩).toFunctor.obj ti_obj := rfl
  have hsndptL : pt (yoneda.obj S) (((L.app ⟨op Z⟩).toFunctor.obj ti_obj).snd) =
      ti ≫ ι i := rfl
  have hti_s : ti ≫ ι i = tj ≫ ι j := by
    have h := hom_eq (yoneda.obj S) isoL.hom.snd
    rw [hsndptL] at h
    exact h
  let iso_ai : ((a i).app ⟨op Z⟩).toFunctor.obj ti_obj ≅ zᵢZ :=
    { hom := isoL.hom.fst
      inv := isoL.inv.fst
      hom_inv_id := congrArg CategoricalPullback.Hom.fst isoL.hom_inv_id
      inv_hom_id := congrArg CategoricalPullback.Hom.fst isoL.inv_hom_id }
  obtain ⟨uP, huP1, huP2⟩ := (huniv i j Z ti tj hti_s).exists
  have hvZf : (uP ≫ q i j) ≫ f i j =
      p ≫ pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) := by
    have h1 : (uP ≫ q i j) ≫ f i j = ti ≫ qq i := by
      rw [Category.assoc, (hq i j).2.2.1, ← Category.assoc, huP1]
    have h2 : ti ≫ qq i = pt (yoneda.obj (U i))
        (((w i).app ⟨op Z⟩).toFunctor.obj
          (((a i).app ⟨op Z⟩).toFunctor.obj ti_obj)) := by
      rw [hti_obj]
      exact (hpt_a i Z ti).symm
    have h3 : pt (yoneda.obj (U i))
          (((w i).app ⟨op Z⟩).toFunctor.obj
            (((a i).app ⟨op Z⟩).toFunctor.obj ti_obj)) =
        pt (yoneda.obj (U i)) (((w i).app ⟨op Z⟩).toFunctor.obj zᵢZ) :=
      hom_eq (yoneda.obj (U i))
        (((w i).app ⟨op Z⟩).toFunctor.mapIso iso_ai).hom
    have h4 : pt (yoneda.obj (U i)) (((w i).app ⟨op Z⟩).toFunctor.obj zᵢZ) =
        p ≫ pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) :=
      hpt_pull (w i) T Z p zᵢ
    rw [h1, h2, h3, h4]
  have hvZg : (uP ≫ q i j) ≫ g i j = p ≫ uⱼ := by
    have h1 : (uP ≫ q i j) ≫ g i j = tj ≫ qq j := by
      rw [Category.assoc, (hq i j).2.2.2, ← Category.assoc, huP2]
    have h2 : tj ≫ qq j = pt (yoneda.obj (U j))
        (((w j).app ⟨op Z⟩).toFunctor.obj
          (((a j).app ⟨op Z⟩).toFunctor.obj (ULift.up (Discrete.mk tj)))) :=
      (hpt_a j Z tj).symm
    have h3 : pt (yoneda.obj (U j))
          (((w j).app ⟨op Z⟩).toFunctor.obj
            (((a j).app ⟨op Z⟩).toFunctor.obj (ULift.up (Discrete.mk tj)))) =
        pt (yoneda.obj (U j)) (((w j).app ⟨op Z⟩).toFunctor.obj zⱼZ) :=
      hom_eq (yoneda.obj (U j))
        (((w j).app ⟨op Z⟩).toFunctor.mapIso ciso).hom
    have h4 : pt (yoneda.obj (U j)) (((w j).app ⟨op Z⟩).toFunctor.obj zⱼZ) =
        p ≫ pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) :=
      hpt_pull (w j) T Z p zⱼ
    rw [h1, h2, h3, h4, huⱼ]
  haveI := (hVopen i j).1
  let ptᵢ : T ⟶ U i :=
    pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ)
  have hrange : Set.range ⇑ptᵢ ⊆ Set.range ⇑(f i j) := by
    intro y hy
    obtain ⟨t, rfl⟩ := hy
    obtain ⟨z, hz⟩ := hpsurj.surj t
    have hcongr : (f i j).base ((uP ≫ q i j).base z) =
        (pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ)).base t := by
      have h2 := congrArg (fun φ : Z ⟶ U i => φ.base z) hvZf
      simp at h2
      have hz' : p.base z = t := hz
      rw [hz'] at h2
      exact h2
    exact ⟨(uP ≫ q i j).base z, hcongr⟩
  let v : T ⟶ V i j := IsOpenImmersion.lift (f i j) ptᵢ hrange
  have hvf : v ≫ f i j =
      pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) :=
    IsOpenImmersion.lift_fac (f i j) _ hrange
  have hpv : p ≫ v = uP ≫ q i j := by
    apply (CategoryTheory.cancel_mono (f i j)).mp
    rw [Category.assoc, hvf, hvZf]
  refine ⟨v, hvf, ?_⟩
  haveI : CategoryTheory.Epi p := AlgebraicGeometry.Flat.epi_of_flat_of_surjective p
  apply (CategoryTheory.cancel_epi p).mp
  rw [← Category.assoc, hpv, hvZg]

end HodgeAtoms.Stack
