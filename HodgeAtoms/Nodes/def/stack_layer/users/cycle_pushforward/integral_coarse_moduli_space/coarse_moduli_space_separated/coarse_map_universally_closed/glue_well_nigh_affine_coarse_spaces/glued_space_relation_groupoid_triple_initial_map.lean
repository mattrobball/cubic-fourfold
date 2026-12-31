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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_triple_initial_pair
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_triple_initial_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space_relation_groupoid_triple_initial_base_change

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The triple chart map to an abstract pullback chart: in the situation of the
relation-chart step, given a scheme `P0` with maps to `M i j` and `M j k` equipped with a
lift operation and joint monicity (as the pullback `M i j ×_{U j} M j k` has), there is a
morphism from the triple fibre product to `P0`, built pointwise from the two pairwise
points through the lift, whose three composites with the chart maps are the outer and
middle coarse points. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_triple_initial_map"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_tripleInitial_map (X : StackInGroupoids.{u})
    {I : Type u}
    (W : I → StackInGroupoids.{u})
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (U : I → Scheme.{u})
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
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
    {i j k : I}
    (P0 : Scheme.{u}) (pf : P0 ⟶ M i j) (ps : P0 ⟶ M j k)
    (hlift : ∀ (T : Scheme.{u}) (a : T ⟶ M i j) (b : T ⟶ M j k),
      a ≫ mj i j = b ≫ mi j k → Quiver.Hom T P0)
    (hlift_fst : ∀ (T : Scheme.{u}) (a : T ⟶ M i j) (b : T ⟶ M j k)
      (h : a ≫ mj i j = b ≫ mi j k), ((hlift T a b) h) ≫ pf = a)
    (hlift_snd : ∀ (T : Scheme.{u}) (a : T ⟶ M i j) (b : T ⟶ M j k)
      (h : a ≫ mj i j = b ≫ mi j k), ((hlift T a b) h) ≫ ps = b)
    (hom_ext : ∀ {T : Scheme.{u}} {x y : T ⟶ P0},
      x ≫ pf = y ≫ pf → x ≫ ps = y ≫ ps → x = y) :
    ∃ C : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k))
        (ofAlgSpace (AlgSpace.ofScheme.obj P0)).toSchPseudofunctor,
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (C.vcomp (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (pf ≫ mi i j)).hom))
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).vcomp
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (w i))))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (C.vcomp (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (pf ≫ mj i j)).hom))
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).vcomp
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp (w j))))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (C.vcomp (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (ps ≫ mj j k)).hom))
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).vcomp
          (w k)))) := by
  have hr1 : ∀ (T : Scheme.{u}ᵒᵖ)
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).obj ⟨T⟩),
      ∃ r : unop T ⟶ M i j,
        r ≫ mi i j = pt (yoneda.obj (U i)) (((w i).app ⟨T⟩).toFunctor.obj y.fst.fst) ∧
        r ≫ mj i j = pt (yoneda.obj (U j)) (((w j).app ⟨T⟩).toFunctor.obj y.fst.snd) :=
    fun T y => (hchar i j (unop T) y.fst.fst
      (pt (yoneda.obj (U j)) (((w j).app ⟨T⟩).toFunctor.obj y.fst.snd))).mp
      ⟨y.fst.snd, y.fst.iso, rfl⟩
  have hr2 : ∀ (T : Scheme.{u}ᵒᵖ)
      (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).obj ⟨T⟩),
      ∃ r : unop T ⟶ M j k,
        r ≫ mi j k = pt (yoneda.obj (U j)) (((w j).app ⟨T⟩).toFunctor.obj y.fst.snd) ∧
        r ≫ mj j k = pt (yoneda.obj (U k)) (((w k).app ⟨T⟩).toFunctor.obj y.snd) :=
    fun T y => (hchar j k (unop T) y.fst.snd
      (pt (yoneda.obj (U k)) (((w k).app ⟨T⟩).toFunctor.obj y.snd))).mp
      ⟨y.snd, y.fst.iso.symm.trans y.iso, rfl⟩
  choose r1 hr1i hr1j using hr1
  choose r2 hr2j hr2k using hr2
  have hrr : ∀ (T : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).obj ⟨T⟩),
      r1 T y ≫ mj i j = r2 T y ≫ mi j k := by
    intro T y
    rw [hr1j, hr2j]
  have liftcomp : ∀ {T' T : Scheme.{u}} (a : T' ⟶ T) (b : T ⟶ M i j) (c : T ⟶ M j k)
      (h : b ≫ mj i j = c ≫ mi j k),
      a ≫ (hlift T b c h) =
        hlift T' (a ≫ b) (a ≫ c) (by rw [Category.assoc, Category.assoc, h]) := by
    intro T' T a b c h
    apply hom_ext
    · exact (Category.assoc a (hlift T b c h) pf).trans
        ((congrArg (fun t => a ≫ t) (hlift_fst T b c h)).trans
          (hlift_fst T' (a ≫ b) (a ≫ c) _).symm)
    · exact (Category.assoc a (hlift T b c h) ps).trans
        ((congrArg (fun t => a ≫ t) (hlift_snd T b c h)).trans
          (hlift_snd T' (a ≫ b) (a ≫ c) _).symm)
  let r : ∀ (T : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).obj ⟨T⟩), Quiver.Hom (unop T) P0 :=
    fun T y => hlift _ (r1 T y) (r2 T y) (hrr T y)
  have hrfst : ∀ (T : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).obj ⟨T⟩),
      r T y ≫ pf = r1 T y :=
    fun T y => hlift_fst _ (r1 T y) (r2 T y) (hrr T y)
  have hrsnd : ∀ (T : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).obj ⟨T⟩),
      r T y ≫ ps = r2 T y :=
    fun T y => hlift_snd _ (r1 T y) (r2 T y) (hrr T y)
  let C : Pseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k))
      (ofAlgSpace (AlgSpace.ofScheme.obj P0)).toSchPseudofunctor :=
    { app T := Functor.toCatHom
        { obj y := ⟨⟨r T.as y⟩⟩
          map {x y} φ := Pseudofunctor.ofPresheaf.homMk (by
            change hlift _ (r1 T.as x) (r2 T.as x) (hrr T.as x) =
              hlift _ (r1 T.as y) (r2 T.as y) (hrr T.as y)
            congr 1
            · apply (het i j).2.2.right_cancellation
              · exact (hr1i T.as x).trans
                  ((Pseudofunctor.ofPresheaf.eq_of_hom (((w i).app T).toFunctor.map φ.fst.fst)).trans
                    (hr1i T.as y).symm)
              · exact (hr1j T.as x).trans
                  ((Pseudofunctor.ofPresheaf.eq_of_hom (((w j).app T).toFunctor.map φ.fst.snd)).trans
                    (hr1j T.as y).symm)
            · apply (het j k).2.2.right_cancellation
              · exact (hr2j T.as x).trans
                  ((Pseudofunctor.ofPresheaf.eq_of_hom (((w j).app T).toFunctor.map φ.fst.snd)).trans
                    (hr2j T.as y).symm)
              · exact (hr2k T.as x).trans
                  ((Pseudofunctor.ofPresheaf.eq_of_hom (((w k).app T).toFunctor.map φ.snd)).trans
                    (hr2k T.as y).symm))
          map_id _ := Subsingleton.elim _ _
          map_comp _ _ := Subsingleton.elim _ _ }
      naturality {T T'} g := Cat.Hom.isoMk (NatIso.ofComponents
        (fun y ↦ Pseudofunctor.ofPresheaf.isoMk (by
          have hqi : pt (yoneda.obj (U i))
              (((w i).app T').toFunctor.obj
                (((W i).toSchPseudofunctor.map g).toFunctor.obj y.fst.fst)) =
              g.as.unop ≫
                pt (yoneda.obj (U i)) (((w i).app T).toFunctor.obj y.fst.fst) :=
            Pseudofunctor.ofPresheaf.eq_of_hom (((w i).naturality g).hom.toNatTrans.app y.fst.fst)
          have hqj : pt (yoneda.obj (U j))
              (((w j).app T').toFunctor.obj
                (((W j).toSchPseudofunctor.map g).toFunctor.obj y.fst.snd)) =
              g.as.unop ≫
                pt (yoneda.obj (U j)) (((w j).app T).toFunctor.obj y.fst.snd) :=
            Pseudofunctor.ofPresheaf.eq_of_hom (((w j).naturality g).hom.toNatTrans.app y.fst.snd)
          have hqk : pt (yoneda.obj (U k))
              (((w k).app T').toFunctor.obj
                (((W k).toSchPseudofunctor.map g).toFunctor.obj y.snd)) =
              g.as.unop ≫
                pt (yoneda.obj (U k)) (((w k).app T).toFunctor.obj y.snd) :=
            Pseudofunctor.ofPresheaf.eq_of_hom (((w k).naturality g).hom.toNatTrans.app y.snd)
          change hlift _ (r1 T'.as (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).map
              g).toFunctor.obj y)) (r2 T'.as (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).map
              g).toFunctor.obj y)) (hrr T'.as (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).map
              g).toFunctor.obj y)) =
            g.as.unop ≫ hlift _ (r1 T.as y) (r2 T.as y) (hrr T.as y)
          rw [liftcomp]
          congr 1
          · apply (het i j).2.2.right_cancellation
            · exact (hr1i T'.as (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).map
              g).toFunctor.obj y)).trans (hqi.trans
                ((congrArg (fun t => g.as.unop ≫ t) (hr1i T.as y).symm).trans
                  (Category.assoc _ _ _).symm))
            · exact (hr1j T'.as (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).map
              g).toFunctor.obj y)).trans (hqj.trans
                ((congrArg (fun t => g.as.unop ≫ t) (hr1j T.as y).symm).trans
                  (Category.assoc _ _ _).symm))
          · apply (het j k).2.2.right_cancellation
            · exact (hr2j T'.as (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).map
              g).toFunctor.obj y)).trans (hqj.trans
                ((congrArg (fun t => g.as.unop ≫ t) (hr2j T.as y).symm).trans
                  (Category.assoc _ _ _).symm))
            · exact (hr2k T'.as (((TauCeti.Stack.twoFiberProduct.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).map
              g).toFunctor.obj y)).trans (hqk.trans
                ((congrArg (fun t => g.as.unop ≫ t) (hr2k T.as y).symm).trans
                  (Category.assoc _ _ _).symm))))
        (fun _ ↦ Subsingleton.elim _ _))
      naturality_naturality _ := by ext; exact Subsingleton.elim _ _
      naturality_id _ := by ext; exact Subsingleton.elim _ _
      naturality_comp _ _ := by ext; exact Subsingleton.elim _ _ }
  have hC_i : Nonempty (Pseudofunctor.StrongTrans.Modification
      (C.vcomp (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (pf ≫ mi i j)).hom))
      (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).vcomp
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (w i))))) := by
    apply modification_pointwise_iff.mpr
    intro T y
    change (AlgSpace.ofScheme.map (pf ≫ mi i j)).hom.app (op T)
        (pt (yoneda.obj P0) (((C.app ⟨op T⟩).toFunctor.obj y))) =
      pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj y.fst.fst)
    rw [AlgSpace.ofScheme_map_hom]
    have h := hr1i (op T) y
    rw [← hrfst (op T) y, Category.assoc] at h
    exact h
  have hC_j : Nonempty (Pseudofunctor.StrongTrans.Modification
      (C.vcomp (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (pf ≫ mj i j)).hom))
      (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).vcomp
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f i) (f j)).vcomp (w j))))) := by
    apply modification_pointwise_iff.mpr
    intro T y
    change (AlgSpace.ofScheme.map (pf ≫ mj i j)).hom.app (op T)
        (pt (yoneda.obj P0) (((C.app ⟨op T⟩).toFunctor.obj y))) =
      pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj y.fst.snd)
    rw [AlgSpace.ofScheme_map_hom]
    have h := hr1j (op T) y
    rw [← hrfst (op T) y, Category.assoc] at h
    exact h
  have hC_k : Nonempty (Pseudofunctor.StrongTrans.Modification
      (C.vcomp (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (ps ≫ mj j k)).hom))
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f i) (f j)).vcomp (f i)) (f k)).vcomp
        (w k)))) := by
    apply modification_pointwise_iff.mpr
    intro T y
    change (AlgSpace.ofScheme.map (ps ≫ mj j k)).hom.app (op T)
        (pt (yoneda.obj P0) (((C.app ⟨op T⟩).toFunctor.obj y))) =
      pt (yoneda.obj (U k)) (((w k).app ⟨op T⟩).toFunctor.obj y.snd)
    rw [AlgSpace.ofScheme_map_hom]
    have h := hr2k (op T) y
    rw [← hrsnd (op T) y, Category.assoc] at h
    exact h
  exact ⟨C, hC_i, hC_j, hC_k⟩

end HodgeAtoms.Stack