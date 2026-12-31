module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels.source_augmentation_naturality_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_join

import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "CechDiagram" X:arg hS:arg f:arg hf:arg a:arg =>
  strictifyRepresentedDiagram
    (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)

local notation "Map" => HodgeAtoms.Stack.ofPresheafHom

/-- A square of index maps gives an arrow between the two reindexings which is the
identity on the common base. -/
private theorem splitJoinReindexSquare {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {f : A ⥤ C} {t : B ⥤ C} {I J K L : Type} (g : J → I) (h : K → J) (g' : L → I) (h' : K → L)
    (hg : ∀ k, g (h k) = g' (h' k)) (w : RelativeCechFibre f t I) :
    ∃ φ : (RelativeCechFibre.reindex (f := f) (t := t) h).obj
          ((RelativeCechFibre.reindex (f := f) (t := t) g).obj w) ⟶
        (RelativeCechFibre.reindex (f := f) (t := t) h').obj
          ((RelativeCechFibre.reindex (f := f) (t := t) g').obj w),
      φ.fst = 𝟙 w.fst := by
  have e : (fun k => g (h k)) = fun k => g' (h' k) := funext hg
  change ∃ φ : (RelativeCechFibre.reindex (f := f) (t := t) (fun k => g (h k))).obj w ⟶
      (RelativeCechFibre.reindex (f := f) (t := t) (fun k => g' (h' k))).obj w, φ.fst = 𝟙 w.fst
  rw [e]
  exact ⟨𝟙 _, rfl⟩

/-- The index map which applies an order embedding to the first block and keeps the second. -/
private def splitJoinBlockMap {m n p : ℕ} (e : Fin n ↪o Fin m) : Fin (n + p) ↪o Fin (m + p) :=
  OrderEmbedding.ofStrictMono
    (Fin.addCases (motive := fun _ => Fin (m + p)) (fun i => Fin.castAdd p (e i))
      (fun i => Fin.natAdd m i))
    (by
      intro x y
      induction x using Fin.addCases with
      | left i =>
        induction y using Fin.addCases with
        | left j =>
          intro h
          simp only [Fin.addCases_left]
          exact (Fin.castAddOrderEmb p).strictMono (e.strictMono
            ((Fin.castAddOrderEmb p).lt_iff_lt.1 h))
        | right j =>
          intro _
          simp only [Fin.addCases_left, Fin.addCases_right, Fin.lt_def, Fin.val_castAdd,
            Fin.val_natAdd]
          omega
      | right i =>
        induction y using Fin.addCases with
        | left j =>
          intro h
          simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h
          omega
        | right j =>
          intro h
          simp only [Fin.addCases_right, Fin.lt_def, Fin.val_natAdd] at h ⊢
          exact Nat.add_lt_add_left (Nat.lt_of_add_lt_add_left h) m)

private theorem splitJoinBlockMap_left {m n p : ℕ} (e : Fin n ↪o Fin m) (i : Fin n) :
    splitJoinBlockMap (p := p) e (Fin.castAdd p i) = Fin.castAdd p (e i) := by
  change Fin.addCases (motive := fun _ => Fin (m + p)) (fun i => Fin.castAdd p (e i))
    (fun i => Fin.natAdd m i) (Fin.castAdd p i) = _
  rw [Fin.addCases_left]

private theorem splitJoinBlockMap_right {m n p : ℕ} (e : Fin n ↪o Fin m) (i : Fin p) :
    splitJoinBlockMap (p := p) e (Fin.natAdd n i) = Fin.natAdd m i := by
  change Fin.addCases (motive := fun _ => Fin (m + p)) (fun i => Fin.castAdd p (e i))
    (fun i => Fin.natAdd m i) (Fin.natAdd n i) = _
  rw [Fin.addCases_right]

/-- Read a comparison of `u ≫ π` with `p ≫ v` at a section `s` of `p`. -/
private noncomputable def splitJoinSectionPaste {Z L M Y : SchPseudofunctor.{u}}
    {s : Z ⟶ L} {p : L ⟶ Z} (i : 𝟙 Z ≅ s ≫ p) (v : Z ⟶ Y) {w : L ⟶ M} {q : M ⟶ Y}
    (e : w ≫ q ≅ p ≫ v) : v ≅ (s ≫ w) ≫ q :=
  (Bicategory.leftUnitor v).symm ≪≫ whiskerRightIso i v ≪≫ associator s p v ≪≫
    whiskerLeftIso s e.symm ≪≫ (associator s w q).symm

/-- The comparison over `X` between the augmentation of the degree-`w` chart of the section
and the chart map of `W`. -/
private noncomputable def splitJoinSectionComparison {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (σ : W.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V) :
    @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) _ W.v
      ((Map (σ ≫ U.obj.hom).hom ≫
          (relativeCechAlgebraicSpaceModels hS f hf a U.obj.right).1.2.inv) ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (f ≫ relativeCechPowerDiagonal (Fin (U.obj.right.unop.len + 1)) S.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (U.obj.right.unop.len + 1)) a.map)) :=
  have h : σ.hom ≫ p.liftedMap.hom = 𝟙 _ := congrArg InducedCategory.Hom.hom hσ
  have i : 𝟙 ((ofAlgSpace W.V).toSchPseudofunctor) ≅ Map σ.hom ≫ Map p.liftedMap.hom :=
    (Pseudofunctor.ofPresheafMapId _).symm ≪≫
      eqToIso (congrArg (fun m => Map m) h.symm) ≪≫
      Pseudofunctor.ofPresheafMapComp σ.hom p.liftedMap.hom
  splitJoinSectionPaste i W.v (associator _ _ _ ≪≫ p.comparison) ≪≫
    whiskerRightIso ((associator (Map σ.hom) (Map U.obj.hom.hom) _).symm ≪≫
      whiskerRightIso (Pseudofunctor.ofPresheafMapComp σ.hom U.obj.hom.hom).symm _) _

/-- Paste the comparison of a lift with the comparison at the section. -/
private noncomputable def splitJoinPaste {Z V L M Y : SchPseudofunctor.{u}} {c : Z ⟶ L}
    {s : L ⟶ Y} {lm : Z ⟶ V} {v : V ⟶ Y} {m : V ⟶ M} {s' : M ⟶ Y} {mm : Z ⟶ M}
    (i : c ≫ s ≅ lm ≫ v) (d : v ≅ m ≫ s') (j : mm ≅ lm ≫ m) : c ≫ s ≅ mm ≫ s' :=
  i ≪≫ whiskerLeftIso lm d ≪≫ (associator lm m s').symm ≪≫ whiskerRightIso j.symm s'

private theorem splitJoinPaste_app {Z V L M Y : SchPseudofunctor.{u}} {c : Z ⟶ L}
    {s : L ⟶ Y} {lm : Z ⟶ V} {v : V ⟶ Y} {m : V ⟶ M} {s' : M ⟶ Y} {mm : Z ⟶ M}
    (i : c ≫ s ≅ lm ≫ v) (d : v ≅ m ≫ s') (j : mm ≅ lm ≫ m)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Z.obj T) :
    ((splitJoinPaste i d j).hom.as.app T).toNatTrans.app x =
      (i.hom.as.app T).toNatTrans.app x ≫
        (d.hom.as.app T).toNatTrans.app ((lm.app T).toFunctor.obj x) ≫
          (s'.app T).toFunctor.map ((j.inv.as.app T).toNatTrans.app x) := by
  change (i.hom.as.app T).toNatTrans.app x ≫
    (d.hom.as.app T).toNatTrans.app ((lm.app T).toFunctor.obj x) ≫ 𝟙 _ ≫
      (s'.app T).toFunctor.map ((j.inv.as.app T).toNatTrans.app x) = _
  erw [Category.id_comp]

/-- The comparison over the base of the chart of a total-site object and the section point
of a lift. -/
private noncomputable def splitJoinComparison {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (σ : W.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V)
    (C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (l : relativeCechEtaleLift hS f hf a C W) :
    (Map C.obj.hom.hom ≫ (relativeCechAlgebraicSpaceModels hS f hf a C.obj.right).1.2.inv) ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (f ≫ relativeCechPowerDiagonal (Fin (C.obj.right.unop.len + 1)) S.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (C.obj.right.unop.len + 1)) a.map) ≅
      (Map (l.liftedMap ≫ σ ≫ U.obj.hom).hom ≫
          (relativeCechAlgebraicSpaceModels hS f hf a U.obj.right).1.2.inv) ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (f ≫ relativeCechPowerDiagonal (Fin (U.obj.right.unop.len + 1)) S.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (U.obj.right.unop.len + 1)) a.map) :=
  splitJoinPaste (lm := Map l.liftedMap.hom) (v := W.v)
    (associator _ _ _ ≪≫ l.comparison)
    (splitJoinSectionComparison hS f hf a W U p σ hσ)
    (whiskerRightIso
        (Pseudofunctor.ofPresheafMapComp l.liftedMap.hom (σ ≫ U.obj.hom).hom) _ ≪≫
      associator _ _ _)

/-- At a point the comparison is the comparison of the lift followed by the section
comparison at the lifted point. -/
private theorem splitJoinComparison_app {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (σ : W.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V)
    (C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (l : relativeCechEtaleLift hS f hf a C W)
    (T : Scheme.{u}ᵒᵖ) (x : C.obj.left.obj.obj T) :
    ((splitJoinComparison hS f hf a W U p σ hσ C l).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ =
      (l.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ ≫
        ((splitJoinSectionComparison hS f hf a W U p σ hσ).hom.as.app ⟨T⟩).toNatTrans.app
          ⟨⟨l.liftedMap.hom.app T x⟩⟩ := by
  refine (splitJoinPaste_app _ _ _ ⟨T⟩ _).trans ?_
  change (𝟙 _ ≫ (l.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩) ≫
    ((splitJoinSectionComparison hS f hf a W U p σ hσ).hom.as.app ⟨T⟩).toNatTrans.app
      ⟨⟨l.liftedMap.hom.app T x⟩⟩ ≫
    ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (f ≫ relativeCechPowerDiagonal (Fin (U.obj.right.unop.len + 1)) S.toSchPseudofunctor)
      (relativeCechPowerHom (Fin (U.obj.right.unop.len + 1)) a.map)).app ⟨T⟩).toFunctor.map
      (𝟙 _ ≫ ((relativeCechAlgebraicSpaceModels hS f hf a U.obj.right).1.2.inv.app
        ⟨T⟩).toFunctor.map (𝟙 _)) = _
  erw [Category.id_comp, Category.id_comp, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The level with one extra block of vertices indexed like `w`. -/
private def splitJoinLevel (w n : SemiSimplexCategoryᵒᵖ) : SemiSimplexCategoryᵒᵖ :=
  op (SemiSimplexCategory.mk ((n.unop.len + 1) + w.unop.len))

/-- The inclusion of the first block, as a face of the joined level. -/
private def splitJoinFirst (w n : SemiSimplexCategoryᵒᵖ) : splitJoinLevel w n ⟶ n :=
  (SemiSimplexCategory.homEquiv (n := n.unop) (m := (splitJoinLevel w n).unop) |>.symm
    (Fin.castAddOrderEmb (w.unop.len + 1))).op

/-- The inclusion of the extra block, as a face of the joined level. -/
private def splitJoinLast (w n : SemiSimplexCategoryᵒᵖ) : splitJoinLevel w n ⟶ w :=
  (SemiSimplexCategory.homEquiv (n := w.unop) (m := (splitJoinLevel w n).unop) |>.symm
    (Fin.natAddOrderEmb (n.unop.len + 1))).op

/-- The face of joined levels which changes only the first block. -/
private def splitJoinFace (w : SemiSimplexCategoryᵒᵖ) {m n : SemiSimplexCategoryᵒᵖ}
    (r : m ⟶ n) : splitJoinLevel w m ⟶ splitJoinLevel w n :=
  (SemiSimplexCategory.homEquiv (n := (splitJoinLevel w n).unop)
      (m := (splitJoinLevel w m).unop) |>.symm
    (splitJoinBlockMap (p := w.unop.len + 1) (SemiSimplexCategory.homEquiv r.unop))).op

private theorem splitJoinFace_first (w : SemiSimplexCategoryᵒᵖ) {m n : SemiSimplexCategoryᵒᵖ}
    (r : m ⟶ n) : splitJoinFace w r ≫ splitJoinFirst w n = splitJoinFirst w m ≫ r := by
  apply Quiver.Hom.unop_inj
  apply SemiSimplexCategory.homEquiv.injective
  apply DFunLike.ext
  intro i
  change splitJoinBlockMap (p := w.unop.len + 1) (SemiSimplexCategory.homEquiv r.unop)
      (Fin.castAdd (w.unop.len + 1) i) =
    Fin.castAdd (w.unop.len + 1) (SemiSimplexCategory.homEquiv r.unop i)
  exact splitJoinBlockMap_left _ i

private theorem splitJoinFace_last (w : SemiSimplexCategoryᵒᵖ) {m n : SemiSimplexCategoryᵒᵖ}
    (r : m ⟶ n) : splitJoinFace w r ≫ splitJoinLast w n = splitJoinLast w m := by
  apply Quiver.Hom.unop_inj
  apply SemiSimplexCategory.homEquiv.injective
  apply DFunLike.ext
  intro i
  change splitJoinBlockMap (p := w.unop.len + 1) (SemiSimplexCategory.homEquiv r.unop)
      (Fin.natAdd (n.unop.len + 1) i) = Fin.natAdd (m.unop.len + 1) i
  exact splitJoinBlockMap_right _ i


/-- A point `y` of the model has arrows from its two blocks to the families `a x` and
`b x`, compatibly over the base. -/
private def splitJoinBlockArrows {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (t : H ⟶ G)
    {k k' : ℕ} {P B : SchemePresheaf.{u}}
    (M : Bicategory.Equivalence (relativeCechLevel.{_, _, u, u+1} (Fin (k+k')) f t)
      (Pseudofunctor.ofPresheaf.{u+1} B))
    (a : Pseudofunctor.ofPresheaf.{u+1} P ⟶ relativeCechLevel.{_, _, u, u+1} (Fin k) f t)
    (b : Pseudofunctor.ofPresheaf.{u+1} P ⟶ relativeCechLevel.{_, _, u, u+1} (Fin k') f t)
    (e : a ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u}
          (f ≫ relativeCechPowerDiagonal (Fin k) G) (relativeCechPowerHom (Fin k) t) ≅
        b ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u}
          (f ≫ relativeCechPowerDiagonal (Fin k') G) (relativeCechPowerHom (Fin k') t))
    (W : Scheme.{u}ᵒᵖ) (x : P.obj W) (y : B.obj W) : Prop :=
  ∃ (α : ((relativeCechReindex.{_, _, u, u+1} (Fin.castAdd (n := k) k') f t).app
          ⟨W⟩).toFunctor.obj ((M.inv.app ⟨W⟩).toFunctor.obj ⟨⟨y⟩⟩) ⟶
        (a.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)
    (β : ((relativeCechReindex.{_, _, u, u+1} (Fin.natAdd (m := k') k) f t).app
          ⟨W⟩).toFunctor.obj ((M.inv.app ⟨W⟩).toFunctor.obj ⟨⟨y⟩⟩) ⟶
        (b.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩),
    α.fst ≫ (e.hom.as.app ⟨W⟩).toNatTrans.app ⟨⟨x⟩⟩ = β.fst

private theorem splitJoinBlockArrows_exists {F G H : SchPseudofunctor.{u}} (f : F ⟶ G)
    (t : H ⟶ G) {k k' : ℕ} {P B : SchemePresheaf.{u}}
    (M : Bicategory.Equivalence (relativeCechLevel.{_, _, u, u+1} (Fin (k+k')) f t)
      (Pseudofunctor.ofPresheaf.{u+1} B))
    (a : Pseudofunctor.ofPresheaf.{u+1} P ⟶ relativeCechLevel.{_, _, u, u+1} (Fin k) f t)
    (b : Pseudofunctor.ofPresheaf.{u+1} P ⟶ relativeCechLevel.{_, _, u, u+1} (Fin k') f t)
    (e : a ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u}
          (f ≫ relativeCechPowerDiagonal (Fin k) G) (relativeCechPowerHom (Fin k) t) ≅
        b ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u}
          (f ≫ relativeCechPowerDiagonal (Fin k') G) (relativeCechPowerHom (Fin k') t)) :
    ∃ q : P ⟶ B,
      (∀ (W : Scheme.{u}ᵒᵖ) (x : P.obj W),
        splitJoinBlockArrows f t M a b e W x (q.app W x)) ∧
      ∀ (W : Scheme.{u}ᵒᵖ) (x : P.obj W) (y : B.obj W),
        splitJoinBlockArrows f t M a b e W x y → y = q.app W x := by
  obtain ⟨q, hq, huniq⟩ := relativeCechJoinSections f t M a b e
  exact ⟨q, hq, fun W x y ⟨α, β, h⟩ => huniq W x y α β h⟩

/-- Arrows on the first block identify the restriction of `q` to that block. -/
private theorem splitJoinBlockArrows_first {F G H : SchPseudofunctor.{u}} (f : F ⟶ G)
    (t : H ⟶ G) {k k' : ℕ} {P A B : SchemePresheaf.{u}}
    (M : Bicategory.Equivalence (relativeCechLevel.{_, _, u, u+1} (Fin (k+k')) f t)
      (Pseudofunctor.ofPresheaf.{u+1} B))
    (N : Bicategory.Equivalence (relativeCechLevel.{_, _, u, u+1} (Fin k) f t)
      (Pseudofunctor.ofPresheaf.{u+1} A))
    (v : P ⟶ A)
    (b : Pseudofunctor.ofPresheaf.{u+1} P ⟶ relativeCechLevel.{_, _, u, u+1} (Fin k') f t)
    (e : (Map v ≫ N.inv) ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u}
          (f ≫ relativeCechPowerDiagonal (Fin k) G) (relativeCechPowerHom (Fin k) t) ≅
        b ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u}
          (f ≫ relativeCechPowerDiagonal (Fin k') G) (relativeCechPowerHom (Fin k') t))
    (q : P ⟶ B)
    (h : ∀ (W : Scheme.{u}ᵒᵖ) (x : P.obj W),
      splitJoinBlockArrows f t M (Map v ≫ N.inv) b e W x (q.app W x)) :
    q ≫ homOfStrongTrans (M.inv ≫
      relativeCechReindex.{_, _, u, u+1} (Fin.castAdd (n := k) k') f t ≫ N.hom) = v :=
  relativeCechJoinFace N M (relativeCechReindex.{_, _, u, u+1} (Fin.castAdd (n := k) k') f t)
    q v (fun W x => let ⟨α, _, _⟩ := h W x; ⟨α⟩)

/-- Arrows on the last block identify the restriction of `q` to that block. -/
private theorem splitJoinBlockArrows_last {F G H : SchPseudofunctor.{u}} (f : F ⟶ G)
    (t : H ⟶ G) {k k' : ℕ} {P A B : SchemePresheaf.{u}}
    (M : Bicategory.Equivalence (relativeCechLevel.{_, _, u, u+1} (Fin (k+k')) f t)
      (Pseudofunctor.ofPresheaf.{u+1} B))
    (N : Bicategory.Equivalence (relativeCechLevel.{_, _, u, u+1} (Fin k') f t)
      (Pseudofunctor.ofPresheaf.{u+1} A))
    (v : P ⟶ A)
    (a : Pseudofunctor.ofPresheaf.{u+1} P ⟶ relativeCechLevel.{_, _, u, u+1} (Fin k) f t)
    (e : a ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u}
          (f ≫ relativeCechPowerDiagonal (Fin k) G) (relativeCechPowerHom (Fin k) t) ≅
        (Map v ≫ N.inv) ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u}
          (f ≫ relativeCechPowerDiagonal (Fin k') G) (relativeCechPowerHom (Fin k') t))
    (q : P ⟶ B)
    (h : ∀ (W : Scheme.{u}ᵒᵖ) (x : P.obj W),
      splitJoinBlockArrows f t M a (Map v ≫ N.inv) e W x (q.app W x)) :
    q ≫ homOfStrongTrans (M.inv ≫
      relativeCechReindex.{_, _, u, u+1} (Fin.natAdd (m := k') k) f t ≫ N.hom) = v :=
  relativeCechJoinFace N M (relativeCechReindex.{_, _, u, u+1} (Fin.natAdd (m := k') k) f t)
    q v (fun W x => let ⟨_, β, _⟩ := h W x; ⟨β⟩)

private theorem splitJoinDiagram_first {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (w n : SemiSimplexCategoryᵒᵖ) :
    ((CechDiagram X hS f hf a).map (splitJoinFirst w n)).hom =
      homOfStrongTrans
        ((relativeCechAlgebraicSpaceModels hS f hf a (splitJoinLevel w n)).1.2.inv ≫
          relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
            (Fin.castAdd (n := n.unop.len + 1) (w.unop.len + 1)) f a.map ≫
          (relativeCechAlgebraicSpaceModels hS f hf a n).1.2.hom) := by
  rfl

private theorem splitJoinDiagram_last {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (w n : SemiSimplexCategoryᵒᵖ) :
    ((CechDiagram X hS f hf a).map (splitJoinLast w n)).hom =
      homOfStrongTrans
        ((relativeCechAlgebraicSpaceModels hS f hf a (splitJoinLevel w n)).1.2.inv ≫
          relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
            (Fin.natAdd (m := w.unop.len + 1) (n.unop.len + 1)) f a.map ≫
          (relativeCechAlgebraicSpaceModels hS f hf a w).1.2.hom) := by
  rfl

/-- A point `y` of the joined level has arrows from its two blocks to the family of the chart
of `C` at `x` and to the family of the section point of the lift at `x`, compatibly over the
base. -/
private def splitJoinArrows {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (σ : W.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V)
    (C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (l : relativeCechEtaleLift hS f hf a C W)
    (T : Scheme.{u}ᵒᵖ) (x : C.obj.left.obj.obj T)
    (y : ((CechDiagram X hS f hf a).obj
      (splitJoinLevel U.obj.right C.obj.right)).obj.obj T) : Prop :=
  splitJoinBlockArrows f a.map (k := C.obj.right.unop.len + 1)
    (k' := U.obj.right.unop.len + 1)
    (relativeCechAlgebraicSpaceModels hS f hf a
      (splitJoinLevel U.obj.right C.obj.right)).1.2
    (Map C.obj.hom.hom ≫ (relativeCechAlgebraicSpaceModels hS f hf a C.obj.right).1.2.inv)
    (Map (l.liftedMap ≫ σ ≫ U.obj.hom).hom ≫
      (relativeCechAlgebraicSpaceModels hS f hf a U.obj.right).1.2.inv)
    (splitJoinComparison hS f hf a W U p σ hσ C l) T x y

/-- The joined sections of one lift and their uniqueness. -/
private theorem splitJoin_sections {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (σ : W.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V)
    (C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (l : relativeCechEtaleLift hS f hf a C W) :
    ∃ q : C.obj.left.obj ⟶ ((CechDiagram X hS f hf a).obj
        (splitJoinLevel U.obj.right C.obj.right)).obj,
      (∀ (T : Scheme.{u}ᵒᵖ) (x : C.obj.left.obj.obj T),
        splitJoinArrows hS f hf a W U p σ hσ C l T x (q.app T x)) ∧
      ∀ (T : Scheme.{u}ᵒᵖ) (x : C.obj.left.obj.obj T)
        (y : ((CechDiagram X hS f hf a).obj
          (splitJoinLevel U.obj.right C.obj.right)).obj.obj T),
        splitJoinArrows hS f hf a W U p σ hσ C l T x y → y = q.app T x := by
  exact splitJoinBlockArrows_exists f a.map (k := C.obj.right.unop.len + 1)
    (k' := U.obj.right.unop.len + 1)
    (relativeCechAlgebraicSpaceModels hS f hf a
      (splitJoinLevel U.obj.right C.obj.right)).1.2
    (Map C.obj.hom.hom ≫ (relativeCechAlgebraicSpaceModels hS f hf a C.obj.right).1.2.inv)
    (Map (l.liftedMap ≫ σ ≫ U.obj.hom).hom ≫
      (relativeCechAlgebraicSpaceModels hS f hf a U.obj.right).1.2.inv)
    (splitJoinComparison hS f hf a W U p σ hσ C l)

/-- The join map of one lift, characterised by its two blocks over every test scheme. -/
private theorem splitJoin_exists {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (σ : W.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V)
    (C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (l : relativeCechEtaleLift hS f hf a C W) :
    ∃ q : C.obj.left ⟶ (CechDiagram X hS f hf a).obj (splitJoinLevel U.obj.right C.obj.right),
      q ≫ (CechDiagram X hS f hf a).map (splitJoinFirst U.obj.right C.obj.right) = C.obj.hom ∧
      q ≫ (CechDiagram X hS f hf a).map (splitJoinLast U.obj.right C.obj.right) =
        l.liftedMap ≫ σ ≫ U.obj.hom ∧
      (∀ (T : Scheme.{u}ᵒᵖ) (x : C.obj.left.obj.obj T),
        splitJoinArrows hS f hf a W U p σ hσ C l T x (q.hom.app T x)) ∧
      ∀ (T : Scheme.{u}ᵒᵖ) (x : C.obj.left.obj.obj T)
        (y : ((CechDiagram X hS f hf a).obj
          (splitJoinLevel U.obj.right C.obj.right)).obj.obj T),
        splitJoinArrows hS f hf a W U p σ hσ C l T x y → y = q.hom.app T x := by
  obtain ⟨q, hq, huniq⟩ := splitJoin_sections hS f hf a W U p σ hσ C l
  refine ⟨ObjectProperty.homMk q, ?_, ?_, hq, huniq⟩
  · apply InducedCategory.hom_ext
    refine (congrArg (fun m => q ≫ m)
      (splitJoinDiagram_first hS f hf a U.obj.right C.obj.right)).trans ?_
    exact splitJoinBlockArrows_first f a.map (k := C.obj.right.unop.len + 1)
      (k' := U.obj.right.unop.len + 1)
      (relativeCechAlgebraicSpaceModels hS f hf a
        (splitJoinLevel U.obj.right C.obj.right)).1.2
      (relativeCechAlgebraicSpaceModels hS f hf a C.obj.right).1.2 C.obj.hom.hom
      (Map (l.liftedMap ≫ σ ≫ U.obj.hom).hom ≫
        (relativeCechAlgebraicSpaceModels hS f hf a U.obj.right).1.2.inv)
      (splitJoinComparison hS f hf a W U p σ hσ C l) q hq
  · apply InducedCategory.hom_ext
    refine (congrArg (fun m => q ≫ m)
      (splitJoinDiagram_last hS f hf a U.obj.right C.obj.right)).trans ?_
    exact splitJoinBlockArrows_last f a.map (k := C.obj.right.unop.len + 1)
      (k' := U.obj.right.unop.len + 1)
      (relativeCechAlgebraicSpaceModels hS f hf a
        (splitJoinLevel U.obj.right C.obj.right)).1.2
      (relativeCechAlgebraicSpaceModels hS f hf a U.obj.right).1.2
      (l.liftedMap ≫ σ ≫ U.obj.hom).hom
      (Map C.obj.hom.hom ≫ (relativeCechAlgebraicSpaceModels hS f hf a C.obj.right).1.2.inv)
      (splitJoinComparison hS f hf a W U p σ hσ C l) q hq

/-- The arrow of the degree-`m` model from the reindexed family of a point of degree `n` to
the family of its face; on the base it is the source augmentation naturality, followed by
the augmentation of a connecting arrow. -/
private theorem splitJoinFaceArrow {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) {n m : SemiSimplexCategoryᵒᵖ} (r : n ⟶ m)
    (T : Scheme.{u}ᵒᵖ)
    (x0 : ((CechDiagram X hS f hf a).obj n).obj.obj T)
    (x1 : ((CechDiagram X hS f hf a).obj m).obj.obj T)
    (k : (ULift.up (Discrete.mk (((CechDiagram X hS f hf a).map r).hom.app T x0)) :
        (Pseudofunctor.ofPresheaf.{u + 1}
          ((CechDiagram X hS f hf a).obj m).obj).obj ⟨T⟩) ⟶ ⟨⟨x1⟩⟩) :
    ∃ na : ((relativeCechReindex.{u + 1, u, u, u + 1}
          (SemiSimplexCategory.homEquiv r.unop) f a.map).app ⟨T⟩).toFunctor.obj
          (((relativeCechAlgebraicSpaceModels hS f hf a n).1.2.inv.app
            ⟨T⟩).toFunctor.obj ⟨⟨x0⟩⟩) ⟶
        ((relativeCechAlgebraicSpaceModels hS f hf a m).1.2.inv.app ⟨T⟩).toFunctor.obj ⟨⟨x1⟩⟩,
      na.fst = ((relativeCechSourceAugmentationNaturality hS f hf a r).inv.as.app
          ⟨T⟩).toNatTrans.app ⟨⟨x0⟩⟩ ≫
        ((relativeCechSourceAugmentation hS f hf a m).app ⟨T⟩).toFunctor.map k := by
  have hnat := (relativeCechSourceAugmentationNaturality_app hS f hf a r T x0).2
  refine ⟨(((relativeCechAlgebraicSpaceModels hS f hf a m).1.2.unit.hom.as.app
      ⟨T⟩).toNatTrans.app _) ≫
    ((relativeCechAlgebraicSpaceModels hS f hf a m).1.2.inv.app ⟨T⟩).toFunctor.map k, ?_⟩
  rw [hnat]
  rfl

/-- A lift over `C` whose map factors through `r` and whose comparison at `x` is `A` followed
by the comparison of `l'` has the same property for the pasted comparisons. -/
private theorem splitJoinComparison_factor {X S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (σ : W.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V)
    {C C' : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a)} (t : C.obj.left ⟶ C'.obj.left)
    (l' : relativeCechEtaleLift hS f hf a C' W)
    (c : relativeCechEtaleObjectAugmentation hS f hf a C ≅ Map (t ≫ l'.liftedMap).hom ≫ W.v)
    (T : Scheme.{u}ᵒᵖ) (x : C.obj.left.obj.obj T)
    (A : ((relativeCechEtaleObjectAugmentation hS f hf a C).app ⟨T⟩).toFunctor.obj ⟨⟨x⟩⟩ ⟶
      ((relativeCechEtaleObjectAugmentation hS f hf a C').app ⟨T⟩).toFunctor.obj
        ⟨⟨t.hom.app T x⟩⟩)
    (hc : (c.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ =
      A ≫ (l'.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨t.hom.app T x⟩⟩) :
    ((splitJoinComparison hS f hf a W U p σ hσ C
          (relativeCechEtaleLift.mk (t ≫ l'.liftedMap) c)).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ =
      A ≫ ((splitJoinComparison hS f hf a W U p σ hσ C' l').hom.as.app
        ⟨T⟩).toNatTrans.app ⟨⟨t.hom.app T x⟩⟩ := by
  refine (splitJoinComparison_app hS f hf a W U p σ hσ C
    (relativeCechEtaleLift.mk (t ≫ l'.liftedMap) c) T x).trans ?_
  refine (congrArg (fun m => m ≫
    ((splitJoinSectionComparison hS f hf a W U p σ hσ).hom.as.app ⟨T⟩).toNatTrans.app
      ⟨⟨l'.liftedMap.hom.app T (t.hom.app T x)⟩⟩) hc).trans ?_
  refine Eq.trans ?_ (congrArg (fun m => A ≫ m)
    (splitJoinComparison_app hS f hf a W U p σ hσ C' l' T (t.hom.app T x)).symm)
  exact Category.assoc _ _ _

/-- The comparisons of a restricted lift are those of the lift, transported along a face. -/
private theorem splitJoinComparison_restrict {X S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (σ : W.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V)
    {C C' : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a)} (r : C ⟶ C')
    (l' : relativeCechEtaleLift hS f hf a C' W)
    (T : Scheme.{u}ᵒᵖ) (x : C.obj.left.obj.obj T) :
    ∃ k : (ULift.up (Discrete.mk (((CechDiagram X hS f hf a).map r.hom.right).hom.app T
          (C.obj.hom.hom.app T x))) :
        (Pseudofunctor.ofPresheaf.{u + 1}
          ((CechDiagram X hS f hf a).obj C'.obj.right).obj).obj ⟨T⟩) ⟶
          ⟨⟨C'.obj.hom.hom.app T (r.hom.left.hom.app T x)⟩⟩,
      ((splitJoinComparison hS f hf a W U p σ hσ C
          (relativeCechEtaleLift.restrict hS f hf a r
            (relativeCechEtaleAugmentationNaturality hS f hf a r) l')).hom.as.app
          ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ =
        (((relativeCechSourceAugmentationNaturality hS f hf a r.hom.right).inv.as.app
            ⟨T⟩).toNatTrans.app ⟨⟨C.obj.hom.hom.app T x⟩⟩ ≫
          ((relativeCechSourceAugmentation hS f hf a C'.obj.right).app ⟨T⟩).toFunctor.map k) ≫
        ((splitJoinComparison hS f hf a W U p σ hσ C' l').hom.as.app
          ⟨T⟩).toNatTrans.app ⟨⟨r.hom.left.hom.app T x⟩⟩ := by
  obtain ⟨k, hk⟩ := relativeCechEtaleAugmentationNaturality_app hS f hf a r ⟨T⟩ x
  have hres := relativeCechEtaleLiftRestrict_app hS f hf a r
    (relativeCechEtaleAugmentationNaturality hS f hf a r) l' ⟨T⟩ x
  exact ⟨k, splitJoinComparison_factor hS f hf a W U p σ hσ r.hom.left l'
    (relativeCechEtaleLift.restrict hS f hf a r
      (relativeCechEtaleAugmentationNaturality hS f hf a r) l').comparison T x _
    (hres.trans (congrArg (fun m => m ≫
      (l'.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨r.hom.left.hom.app T x⟩⟩) hk))⟩

/-- The join arrows are natural in the total-site object. -/
private theorem splitJoin_natural {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (σ : W.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V)
    {C C' : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a)} (r : C ⟶ C')
    (l' : relativeCechEtaleLift hS f hf a C' W)
    (T : Scheme.{u}ᵒᵖ) (x : C.obj.left.obj.obj T)
    (y : ((CechDiagram X hS f hf a).obj
      (splitJoinLevel U.obj.right C.obj.right)).obj.obj T)
    (hy : splitJoinArrows hS f hf a W U p σ hσ C
      (relativeCechEtaleLift.restrict hS f hf a r
        (relativeCechEtaleAugmentationNaturality hS f hf a r) l') T x y) :
    splitJoinArrows hS f hf a W U p σ hσ C' l' T (r.hom.left.hom.app T x)
      ((((CechDiagram X hS f hf a).map
        (splitJoinFace U.obj.right r.hom.right)).hom.app T) y) := by
  obtain ⟨α, β, hαβ⟩ := hy
  obtain ⟨k, hk⟩ := splitJoinComparison_restrict hS f hf a W U p σ hσ r l' T x
  obtain ⟨na, hna⟩ := splitJoinFaceArrow hS f hf a r.hom.right T _ _ k
  let M := (relativeCechAlgebraicSpaceModels hS f hf a
    (splitJoinLevel U.obj.right C.obj.right)).1.2
  let M' := (relativeCechAlgebraicSpaceModels hS f hf a
    (splitJoinLevel U.obj.right C'.obj.right)).1.2
  let z := (M.inv.app ⟨T⟩).toFunctor.obj ⟨⟨y⟩⟩
  let w := ((relativeCechReindex.{u + 1, u, u, u + 1}
    (fun i => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map
      (splitJoinFace U.obj.right r.hom.right).unop i) f a.map).app ⟨T⟩).toFunctor.obj z
  let η := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp M'.unit ⟨T⟩)).app w).inv
  obtain ⟨φ, hφ⟩ := splitJoinReindexSquare (f := (f.app ⟨T⟩).toFunctor)
    (t := (a.map.app ⟨T⟩).toFunctor)
    (splitJoinBlockMap (p := U.obj.right.unop.len + 1)
      (SemiSimplexCategory.homEquiv r.hom.right.unop))
    (Fin.castAdd (n := C'.obj.right.unop.len + 1) (U.obj.right.unop.len + 1))
    (Fin.castAdd (n := C.obj.right.unop.len + 1) (U.obj.right.unop.len + 1))
    (SemiSimplexCategory.homEquiv r.hom.right.unop)
    (fun i => splitJoinBlockMap_left _ i) z
  obtain ⟨ψ, hψ⟩ := splitJoinReindexSquare (f := (f.app ⟨T⟩).toFunctor)
    (t := (a.map.app ⟨T⟩).toFunctor)
    (splitJoinBlockMap (p := U.obj.right.unop.len + 1)
      (SemiSimplexCategory.homEquiv r.hom.right.unop))
    (Fin.natAdd (m := U.obj.right.unop.len + 1) (C'.obj.right.unop.len + 1))
    (Fin.natAdd (m := U.obj.right.unop.len + 1) (C.obj.right.unop.len + 1))
    id (fun i => splitJoinBlockMap_right _ i) z
  refine ⟨((relativeCechReindex.{u + 1, u, u, u + 1}
        (Fin.castAdd (n := C'.obj.right.unop.len + 1) (U.obj.right.unop.len + 1)) f a.map).app
          ⟨T⟩).toFunctor.map η ≫ φ ≫
      ((relativeCechReindex.{u + 1, u, u, u + 1}
        (SemiSimplexCategory.homEquiv r.hom.right.unop) f a.map).app ⟨T⟩).toFunctor.map α ≫ na,
    ((relativeCechReindex.{u + 1, u, u, u + 1}
        (Fin.natAdd (m := U.obj.right.unop.len + 1) (C'.obj.right.unop.len + 1)) f a.map).app
          ⟨T⟩).toFunctor.map η ≫ ψ ≫ β, ?_⟩
  change (η.fst ≫ φ.fst ≫ α.fst ≫ na.fst) ≫ _ = η.fst ≫ ψ.fst ≫ β.fst
  rw [hφ, hψ, ← hαβ, hk, hna]
  erw [Category.id_comp, Category.id_comp]
  exact (Category.assoc _ _ _).trans (congrArg (fun m => η.fst ≫ m) (Category.assoc _ _ _))

/-- Objects of the fibres of a stack of sections have at most one arrow between them. -/
private theorem splitJoinSubsingletonHom {P : SchemePresheaf.{u}}
    {T : LocallyDiscrete Scheme.{u}ᵒᵖ} (x y : (Pseudofunctor.ofPresheaf.{u + 1} P).obj T) :
    Subsingleton (x ⟶ y) := by
  exact ⟨fun f g => by
    have : ∀ a b : Discrete (P.obj T.as), Subsingleton (a ⟶ b) := fun a b => inferInstance
    exact (this x.down y.down).elim f g⟩

/-- The pasted comparison at a point. -/
private theorem splitJoinSectionPaste_app {Z L M Y : SchPseudofunctor.{u}}
    {s : Z ⟶ L} {p : L ⟶ Z} (i : 𝟙 Z ≅ s ≫ p) (v : Z ⟶ Y) {w : L ⟶ M} {q : M ⟶ Y}
    (e : w ≫ q ≅ p ≫ v) (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : Z.obj T) :
    ((splitJoinSectionPaste i v e).hom.as.app T).toNatTrans.app y =
      (v.app T).toFunctor.map ((i.hom.as.app T).toNatTrans.app y) ≫
        (e.inv.as.app T).toNatTrans.app ((s.app T).toFunctor.obj y) := by
  change 𝟙 _ ≫ (v.app T).toFunctor.map ((i.hom.as.app T).toNatTrans.app y) ≫ 𝟙 _ ≫
    (e.inv.as.app T).toNatTrans.app ((s.app T).toFunctor.obj y) ≫ 𝟙 _ = _
  erw [Category.id_comp, Category.id_comp, Category.comp_id]

/-- The comparison at the section is the inverse of the comparison of the lift. -/
private theorem splitJoinSectionComparison_app {X S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (σ : W.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V) (T : Scheme.{u}ᵒᵖ) (y : W.V.obj.obj T) :
    ∃ (δ : (ULift.up (Discrete.mk y) : (Pseudofunctor.ofPresheaf.{u + 1} W.V.obj).obj ⟨T⟩) ⟶
          ⟨⟨p.liftedMap.hom.app T (σ.hom.app T y)⟩⟩)
      (κ : (ULift.up (Discrete.mk (U.obj.hom.hom.app T (σ.hom.app T y))) :
          (Pseudofunctor.ofPresheaf.{u + 1} ((CechDiagram X hS f hf a).obj U.obj.right).obj).obj
            ⟨T⟩) ⟶ ⟨⟨(σ ≫ U.obj.hom).hom.app T y⟩⟩),
      ((splitJoinSectionComparison hS f hf a W U p σ hσ).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩ =
        (W.v.app ⟨T⟩).toFunctor.map δ ≫
          (p.comparison.inv.as.app ⟨T⟩).toNatTrans.app ⟨⟨σ.hom.app T y⟩⟩ ≫
          ((relativeCechSourceAugmentation hS f hf a U.obj.right).app ⟨T⟩).toFunctor.map κ := by
  have h : σ.hom ≫ p.liftedMap.hom = 𝟙 _ := congrArg InducedCategory.Hom.hom hσ
  let i : 𝟙 ((ofAlgSpace W.V).toSchPseudofunctor) ≅ Map σ.hom ≫ Map p.liftedMap.hom :=
    (Pseudofunctor.ofPresheafMapId _).symm ≪≫
      eqToIso (congrArg (fun m => Map m) h.symm) ≪≫
      Pseudofunctor.ofPresheafMapComp σ.hom p.liftedMap.hom
  let κ := ((Pseudofunctor.ofPresheafMapComp σ.hom U.obj.hom.hom).inv.as.app ⟨T⟩).toNatTrans.app
    ⟨⟨y⟩⟩
  refine ⟨(i.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩, κ, ?_⟩
  have h1 := splitJoinSectionPaste_app i W.v (associator _ _ _ ≪≫ p.comparison) ⟨T⟩ ⟨⟨y⟩⟩
  refine Eq.trans (b := ((splitJoinSectionPaste i W.v (associator _ _ _ ≪≫
      p.comparison)).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩ ≫
    ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (f ≫ relativeCechPowerDiagonal (Fin (U.obj.right.unop.len + 1)) S.toSchPseudofunctor)
      (relativeCechPowerHom (Fin (U.obj.right.unop.len + 1)) a.map)).app ⟨T⟩).toFunctor.map
      (𝟙 _ ≫ ((relativeCechAlgebraicSpaceModels hS f hf a U.obj.right).1.2.inv.app
        ⟨T⟩).toFunctor.map κ)) rfl ?_
  rw [h1]
  change (_ ≫ (p.comparison.inv.as.app ⟨T⟩).toNatTrans.app ⟨⟨σ.hom.app T y⟩⟩ ≫ 𝟙 _) ≫ _ = _
  erw [Category.id_comp, Category.comp_id, Category.assoc]
  rfl

/-- The comparison of a chart with the section point is trivial at the section point. -/
private theorem splitJoinComparison_section {X S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (σ : W.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V) (T : Scheme.{u}ᵒᵖ) (w : U.obj.left.obj.obj T)
    (hw : σ.hom.app T (p.liftedMap.hom.app T w) = w)
    (κ : (ULift.up (Discrete.mk (U.obj.hom.hom.app T w)) :
          (Pseudofunctor.ofPresheaf.{u + 1} ((CechDiagram X hS f hf a).obj U.obj.right).obj).obj
            ⟨T⟩) ⟶ ⟨⟨(p.liftedMap ≫ σ ≫ U.obj.hom).hom.app T w⟩⟩) :
    ((splitJoinComparison hS f hf a W U p σ hσ U p).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨w⟩⟩ =
      ((relativeCechSourceAugmentation hS f hf a U.obj.right).app ⟨T⟩).toFunctor.map κ := by
  obtain ⟨δ, κ', h⟩ := splitJoinSectionComparison_app hS f hf a W U p σ hσ T
    (p.liftedMap.hom.app T w)
  refine (splitJoinComparison_app hS f hf a W U p σ hσ U p T w).trans ?_
  refine (congrArg (fun m => (p.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨w⟩⟩ ≫ m) h).trans ?_
  have key : ∀ (w' : U.obj.left.obj.obj T) (_ : w' = w)
      (δ : (ULift.up (Discrete.mk (p.liftedMap.hom.app T w)) :
          (Pseudofunctor.ofPresheaf.{u + 1} W.V.obj).obj ⟨T⟩) ⟶
          ⟨⟨p.liftedMap.hom.app T w'⟩⟩)
      (κ' : (ULift.up (Discrete.mk (U.obj.hom.hom.app T w')) :
          (Pseudofunctor.ofPresheaf.{u + 1} ((CechDiagram X hS f hf a).obj U.obj.right).obj).obj
            ⟨T⟩) ⟶ ⟨⟨(p.liftedMap ≫ σ ≫ U.obj.hom).hom.app T w⟩⟩),
      (p.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨w⟩⟩ ≫ (W.v.app ⟨T⟩).toFunctor.map δ ≫
          (p.comparison.inv.as.app ⟨T⟩).toNatTrans.app ⟨⟨w'⟩⟩ ≫
          ((relativeCechSourceAugmentation hS f hf a U.obj.right).app ⟨T⟩).toFunctor.map κ' =
        ((relativeCechSourceAugmentation hS f hf a U.obj.right).app ⟨T⟩).toFunctor.map κ := by
    rintro w' rfl δ κ'
    have hδ : δ = 𝟙 _ := (splitJoinSubsingletonHom _ _).elim _ _
    have hκ : κ' = κ := (splitJoinSubsingletonHom _ _).elim _ _
    subst hδ hκ
    have hinv : (p.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨w'⟩⟩ ≫
        (p.comparison.inv.as.app ⟨T⟩).toNatTrans.app ⟨⟨w'⟩⟩ = 𝟙 _ :=
      congrArg (fun m => (m.as.app ⟨T⟩).toNatTrans.app ⟨⟨w'⟩⟩) p.comparison.hom_inv_id
    have aux : ∀ {A : Type (u + 1)} [Category.{u} A] {a₁ a₂ a₃ : A} (g : a₁ ⟶ a₂) (δ : a₂ ⟶ a₂)
        (h : a₂ ⟶ a₁) (r : a₁ ⟶ a₃), δ = 𝟙 _ → g ≫ h = 𝟙 _ → g ≫ δ ≫ h ≫ r = r := by
      intro A _ a₁ a₂ a₃ g δ h r h₁ h₂
      rw [h₁, Category.id_comp, ← Category.assoc, h₂, Category.id_comp]
    exact aux _ _ _ _ (CategoryTheory.Functor.map_id _ _) hinv
  exact key _ hw δ κ'

/-- In a functor out of a category with at most one arrow between objects, composites of images
only depend on their ends. -/
private theorem splitJoinThinComp {D A : Type*} [Category* D] [Category* A] (F : D ⥤ A)
    (hD : ∀ x y : D, Subsingleton (x ⟶ y)) {o : A} {b₁ b₂ b₃ b₄ : D} (n : o ⟶ F.obj b₁)
    (k' : b₁ ⟶ b₂) (κ : b₂ ⟶ b₃) (κ₁ : b₃ ⟶ b₄) (k₁ : b₁ ⟶ b₄) :
    ((n ≫ F.map k') ≫ F.map κ) ≫ F.map κ₁ = n ≫ F.map k₁ := by
  rw [(hD _ _).elim k₁ (k' ≫ κ ≫ κ₁)]
  simp only [Category.assoc, F.map_comp]

/-- Equal lifts have the same comparison with the section point. -/
private theorem splitJoinComparison_congr {X S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U E : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (σ : W.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V) (l l' : relativeCechEtaleLift hS f hf a E W) (h : l = l')
    (T : Scheme.{u}ᵒᵖ) (z : E.obj.left.obj.obj T)
    (κ : (ULift.up (Discrete.mk ((l'.liftedMap ≫ σ ≫ U.obj.hom).hom.app T z)) :
          (Pseudofunctor.ofPresheaf.{u + 1} ((CechDiagram X hS f hf a).obj U.obj.right).obj).obj
            ⟨T⟩) ⟶ ⟨⟨(l.liftedMap ≫ σ ≫ U.obj.hom).hom.app T z⟩⟩) :
    ((splitJoinComparison hS f hf a W U p σ hσ E l).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩ =
      ((splitJoinComparison hS f hf a W U p σ hσ E l').hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩ ≫
        ((relativeCechSourceAugmentation hS f hf a U.obj.right).app ⟨T⟩).toFunctor.map κ := by
  subst h
  have hκ : κ = 𝟙 _ := (splitJoinSubsingletonHom _ _).elim _ _
  subst hκ
  refine Eq.symm ?_
  refine (congrArg (fun m => ((splitJoinComparison hS f hf a W U p σ hσ E l).hom.as.app
    ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩ ≫ m) (CategoryTheory.Functor.map_id _ _)).trans ?_
  exact Category.comp_id _

/-- A point `z` of a chart with two arrows to `U` under which the two restrictions of the lift
`p` agree, the second arrow landing in the section: the base components agree. -/
private theorem splitJoinEdgeComparison {X S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U E : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (σ : W.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V) (d₀ d₁ : E ⟶ U)
    (hedge : relativeCechEtaleLift.restrict hS f hf a d₀
        (relativeCechEtaleAugmentationNaturality hS f hf a d₀) p =
      relativeCechEtaleLift.restrict hS f hf a d₁
        (relativeCechEtaleAugmentationNaturality hS f hf a d₁) p)
    (T : Scheme.{u}ᵒᵖ) (z : E.obj.left.obj.obj T) (x : U.obj.left.obj.obj T)
    (h₀ : d₀.hom.left.hom.app T z = x)
    (h₁ : d₁.hom.left.hom.app T z = σ.hom.app T (p.liftedMap.hom.app T x))
    (k₀ : (ULift.up (Discrete.mk (((CechDiagram X hS f hf a).map d₀.hom.right).hom.app T
          (E.obj.hom.hom.app T z))) :
        (Pseudofunctor.ofPresheaf.{u + 1}
          ((CechDiagram X hS f hf a).obj U.obj.right).obj).obj ⟨T⟩) ⟶
          ⟨⟨U.obj.hom.hom.app T x⟩⟩)
    (k₁ : (ULift.up (Discrete.mk (((CechDiagram X hS f hf a).map d₁.hom.right).hom.app T
          (E.obj.hom.hom.app T z))) :
        (Pseudofunctor.ofPresheaf.{u + 1}
          ((CechDiagram X hS f hf a).obj U.obj.right).obj).obj ⟨T⟩) ⟶
          ⟨⟨(p.liftedMap ≫ σ ≫ U.obj.hom).hom.app T x⟩⟩) :
    (((relativeCechSourceAugmentationNaturality hS f hf a d₀.hom.right).inv.as.app
            ⟨T⟩).toNatTrans.app ⟨⟨E.obj.hom.hom.app T z⟩⟩ ≫
          ((relativeCechSourceAugmentation hS f hf a U.obj.right).app ⟨T⟩).toFunctor.map k₀) ≫
        ((splitJoinComparison hS f hf a W U p σ hσ U p).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩ =
      ((relativeCechSourceAugmentationNaturality hS f hf a d₁.hom.right).inv.as.app
            ⟨T⟩).toNatTrans.app ⟨⟨E.obj.hom.hom.app T z⟩⟩ ≫
          ((relativeCechSourceAugmentation hS f hf a U.obj.right).app ⟨T⟩).toFunctor.map k₁ := by
  subst h₀
  obtain ⟨k₀', hk₀⟩ := splitJoinComparison_restrict hS f hf a W U p σ hσ d₀ p T z
  obtain ⟨k₁', hk₁⟩ := splitJoinComparison_restrict hS f hf a W U p σ hσ d₁ p T z
  have hk : k₀' = k₀ := (splitJoinSubsingletonHom _ _).elim _ _
  subst hk
  have hsec : ∀ v : W.V.obj.obj T, p.liftedMap.hom.app T (σ.hom.app T v) = v := fun v =>
    congrArg (fun m : W.V ⟶ W.V => m.hom.app T v) hσ
  have hw : σ.hom.app T (p.liftedMap.hom.app T (d₁.hom.left.hom.app T z)) =
      d₁.hom.left.hom.app T z := by
    rw [h₁, hsec]
  have hκ : U.obj.hom.hom.app T (d₁.hom.left.hom.app T z) =
      (p.liftedMap ≫ σ ≫ U.obj.hom).hom.app T (d₁.hom.left.hom.app T z) :=
    congrArg (U.obj.hom.hom.app T) hw.symm
  have hκ₁ : (p.liftedMap ≫ σ ≫ U.obj.hom).hom.app T (d₁.hom.left.hom.app T z) =
      (p.liftedMap ≫ σ ≫ U.obj.hom).hom.app T (d₀.hom.left.hom.app T z) :=
    congrArg (fun t => U.obj.hom.hom.app T (σ.hom.app T t))
      ((congrArg (p.liftedMap.hom.app T) h₁).trans (hsec _))
  let κ : (ULift.up (Discrete.mk (U.obj.hom.hom.app T (d₁.hom.left.hom.app T z))) :
        (Pseudofunctor.ofPresheaf.{u + 1}
          ((CechDiagram X hS f hf a).obj U.obj.right).obj).obj ⟨T⟩) ⟶
      ⟨⟨(p.liftedMap ≫ σ ≫ U.obj.hom).hom.app T (d₁.hom.left.hom.app T z)⟩⟩ :=
    eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hκ)
  let κ₁ : (ULift.up (Discrete.mk ((p.liftedMap ≫ σ ≫ U.obj.hom).hom.app T
          (d₁.hom.left.hom.app T z))) :
        (Pseudofunctor.ofPresheaf.{u + 1}
          ((CechDiagram X hS f hf a).obj U.obj.right).obj).obj ⟨T⟩) ⟶
      ⟨⟨(p.liftedMap ≫ σ ≫ U.obj.hom).hom.app T (d₀.hom.left.hom.app T z)⟩⟩ :=
    eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hκ₁)
  have h2 := splitJoinComparison_section hS f hf a W U p σ hσ T (d₁.hom.left.hom.app T z) hw κ
  refine hk₀.symm.trans ((splitJoinComparison_congr hS f hf a W U E p σ hσ _ _ hedge T z
    κ₁).trans ?_)
  refine (congrArg (fun m => m ≫ ((relativeCechSourceAugmentation hS f hf a
    U.obj.right).app ⟨T⟩).toFunctor.map κ₁) (hk₁.trans (congrArg (fun m =>
      (((relativeCechSourceAugmentationNaturality hS f hf a d₁.hom.right).inv.as.app
            ⟨T⟩).toNatTrans.app ⟨⟨E.obj.hom.hom.app T z⟩⟩ ≫
          ((relativeCechSourceAugmentation hS f hf a U.obj.right).app ⟨T⟩).toFunctor.map k₁') ≫ m)
        h2))).trans ?_
  exact splitJoinThinComp ((relativeCechSourceAugmentation hS f hf a U.obj.right).app
    ⟨T⟩).toFunctor (fun x y => splitJoinSubsingletonHom x y) _ k₁' κ κ₁ k₁

/-- The join of the universal lift with its section point is an edge of the kernel pair. -/
private theorem splitJoinEdge {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U E : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (σ : W.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V) (d₀ d₁ : E ⟶ U)
    (hedge : relativeCechEtaleLift.restrict hS f hf a d₀
        (relativeCechEtaleAugmentationNaturality hS f hf a d₀) p =
      relativeCechEtaleLift.restrict hS f hf a d₁
        (relativeCechEtaleAugmentationNaturality hS f hf a d₁) p)
    (s : U.obj.left ⟶ E.obj.left) (hs₀ : s ≫ d₀.hom.left = 𝟙 _)
    (hs₁ : s ≫ d₁.hom.left = p.liftedMap ≫ σ)
    (b : E.obj.right ⟶ splitJoinLevel U.obj.right U.obj.right)
    (hb₀ : b ≫ splitJoinFirst U.obj.right U.obj.right = d₀.hom.right)
    (hb₁ : b ≫ splitJoinLast U.obj.right U.obj.right = d₁.hom.right)
    (T : Scheme.{u}ᵒᵖ) (x : U.obj.left.obj.obj T) :
    splitJoinArrows hS f hf a W U p σ hσ U p T x
      (((CechDiagram X hS f hf a).map b).hom.app T
        (E.obj.hom.hom.app T (s.hom.app T x))) := by
  let z := s.hom.app T x
  let e₀ := E.obj.hom.hom.app T z
  have h₀ : d₀.hom.left.hom.app T z = x :=
    congrArg (fun m : U.obj.left ⟶ U.obj.left => m.hom.app T x) hs₀
  have h₁ : d₁.hom.left.hom.app T z = σ.hom.app T (p.liftedMap.hom.app T x) :=
    congrArg (fun m : U.obj.left ⟶ U.obj.left => m.hom.app T x) hs₁
  have hX₀ : ((CechDiagram X hS f hf a).map d₀.hom.right).hom.app T e₀ =
      U.obj.hom.hom.app T x :=
    (congrArg (fun m : E.obj.left ⟶ (CechDiagram X hS f hf a).obj U.obj.right =>
      m.hom.app T z) d₀.hom.w).symm.trans (congrArg (U.obj.hom.hom.app T) h₀)
  have hX₁ : ((CechDiagram X hS f hf a).map d₁.hom.right).hom.app T e₀ =
      (p.liftedMap ≫ σ ≫ U.obj.hom).hom.app T x :=
    (congrArg (fun m : E.obj.left ⟶ (CechDiagram X hS f hf a).obj U.obj.right =>
      m.hom.app T z) d₁.hom.w).symm.trans (congrArg (U.obj.hom.hom.app T) h₁)
  let k₀ : (ULift.up (Discrete.mk (((CechDiagram X hS f hf a).map d₀.hom.right).hom.app T e₀)) :
        (Pseudofunctor.ofPresheaf.{u + 1}
          ((CechDiagram X hS f hf a).obj U.obj.right).obj).obj ⟨T⟩) ⟶
          ⟨⟨U.obj.hom.hom.app T x⟩⟩ := eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hX₀)
  let k₁ : (ULift.up (Discrete.mk (((CechDiagram X hS f hf a).map d₁.hom.right).hom.app T e₀)) :
        (Pseudofunctor.ofPresheaf.{u + 1}
          ((CechDiagram X hS f hf a).obj U.obj.right).obj).obj ⟨T⟩) ⟶
          ⟨⟨(p.liftedMap ≫ σ ≫ U.obj.hom).hom.app T x⟩⟩ :=
    eqToHom (congrArg (fun t => ULift.up (Discrete.mk t)) hX₁)
  have hcomp := splitJoinEdgeComparison hS f hf a W U E p σ hσ d₀ d₁ hedge T z x h₀ h₁ k₀ k₁
  obtain ⟨na₀, hna₀⟩ := splitJoinFaceArrow hS f hf a d₀.hom.right T e₀ _ k₀
  obtain ⟨na₁, hna₁⟩ := splitJoinFaceArrow hS f hf a d₁.hom.right T e₀ _ k₁
  let M := (relativeCechAlgebraicSpaceModels hS f hf a E.obj.right).1.2
  let M' := (relativeCechAlgebraicSpaceModels hS f hf a
    (splitJoinLevel U.obj.right U.obj.right)).1.2
  let ζ := (M.inv.app ⟨T⟩).toFunctor.obj ⟨⟨e₀⟩⟩
  let w := ((relativeCechReindex.{u + 1, u, u, u + 1}
    (fun i => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map
      b.unop i) f a.map).app ⟨T⟩).toFunctor.obj ζ
  let η := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp M'.unit ⟨T⟩)).app w).inv
  have hi₀ : ∀ i, SemiSimplexCategory.homEquiv b.unop
      (Fin.castAdd (n := U.obj.right.unop.len + 1) (U.obj.right.unop.len + 1) i) =
      SemiSimplexCategory.homEquiv d₀.hom.right.unop i := fun i => by
    rw [← hb₀]; rfl
  have hi₁ : ∀ i, SemiSimplexCategory.homEquiv b.unop
      (Fin.natAdd (m := U.obj.right.unop.len + 1) (U.obj.right.unop.len + 1) i) =
      SemiSimplexCategory.homEquiv d₁.hom.right.unop i := fun i => by
    rw [← hb₁]; rfl
  obtain ⟨φ, hφ⟩ := splitJoinReindexSquare (f := (f.app ⟨T⟩).toFunctor)
    (t := (a.map.app ⟨T⟩).toFunctor) (SemiSimplexCategory.homEquiv b.unop)
    (Fin.castAdd (n := U.obj.right.unop.len + 1) (U.obj.right.unop.len + 1))
    (SemiSimplexCategory.homEquiv d₀.hom.right.unop) id hi₀ ζ
  obtain ⟨ψ, hψ⟩ := splitJoinReindexSquare (f := (f.app ⟨T⟩).toFunctor)
    (t := (a.map.app ⟨T⟩).toFunctor) (SemiSimplexCategory.homEquiv b.unop)
    (Fin.natAdd (m := U.obj.right.unop.len + 1) (U.obj.right.unop.len + 1))
    (SemiSimplexCategory.homEquiv d₁.hom.right.unop) id hi₁ ζ
  refine ⟨((relativeCechReindex.{u + 1, u, u, u + 1}
        (Fin.castAdd (n := U.obj.right.unop.len + 1) (U.obj.right.unop.len + 1)) f a.map).app
          ⟨T⟩).toFunctor.map η ≫ φ ≫ na₀,
    ((relativeCechReindex.{u + 1, u, u, u + 1}
        (Fin.natAdd (m := U.obj.right.unop.len + 1) (U.obj.right.unop.len + 1)) f a.map).app
          ⟨T⟩).toFunctor.map η ≫ ψ ≫ na₁, ?_⟩
  change (η.fst ≫ φ.fst ≫ na₀.fst) ≫ _ = η.fst ≫ ψ.fst ≫ na₁.fst
  rw [hφ, hψ, hna₀, hna₁]
  erw [Category.id_comp, Category.id_comp]
  exact (Category.assoc _ _ _).trans (congrArg (fun m => η.fst ≫ m) hcomp)

/-- Split-chart join maps. For a lift `p` of the chart `W` over a total-site object `U` with
a section `σ`, every lift of `W` over a total-site object `C` joins the chart of `C` to the
point `σ` of its lifted point by a map to a level with one extra block of vertices,
naturally in `C`. -/
@[blueprint "relative_cech_split_join_maps"]
theorem relativeCechSplitJoinMaps {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (σ : W.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V) :
    ∃ (J : SemiSimplexCategoryᵒᵖ → SemiSimplexCategoryᵒᵖ) (ι : ∀ n, J n ⟶ n)
      (v : ∀ n, J n ⟶ U.obj.right)
      (Jm : ∀ {m n : SemiSimplexCategoryᵒᵖ}, (m ⟶ n) → (J m ⟶ J n))
      (q : ∀ (C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a)),
        relativeCechEtaleLift hS f hf a C W →
          (C.obj.left ⟶ (CechDiagram X hS f hf a).obj (J C.obj.right))),
      (∀ {m n : SemiSimplexCategoryᵒᵖ} (r : m ⟶ n), Jm r ≫ ι n = ι m ≫ r) ∧
      (∀ {m n : SemiSimplexCategoryᵒᵖ} (r : m ⟶ n), Jm r ≫ v n = v m) ∧
      (∀ C l, q C l ≫ (CechDiagram X hS f hf a).map (ι C.obj.right) = C.obj.hom) ∧
      (∀ C l, q C l ≫ (CechDiagram X hS f hf a).map (v C.obj.right) =
        l.liftedMap ≫ σ ≫ U.obj.hom) ∧
      (∀ {C C' : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a)} (r : C ⟶ C')
          (l' : relativeCechEtaleLift hS f hf a C' W),
        q C ((relativeCechEtalePullbackRepresentable hS f hf a W).map r.op l') ≫
          (CechDiagram X hS f hf a).map (Jm r.hom.right) = r.hom.left ≫ q C' l') := by
  choose q hfirst hlast harrows huniq using
    fun (C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
      (l : relativeCechEtaleLift hS f hf a C W) =>
    splitJoin_exists hS f hf a W U p σ hσ C l
  refine ⟨splitJoinLevel U.obj.right, splitJoinFirst U.obj.right, splitJoinLast U.obj.right,
    fun r => splitJoinFace U.obj.right r, q, fun r => splitJoinFace_first _ r,
    fun r => splitJoinFace_last _ r, hfirst, hlast, ?_⟩
  intro C C' r l'
  apply InducedCategory.hom_ext
  ext T x
  exact huniq C' l' T _ _ (splitJoin_natural hS f hf a W U p σ hσ r l' T x _
    (harrows C _ T x))

/-- An arrow to a joined level is determined by its two blocks. -/
private theorem splitJoinLevel_hom_ext (w : SemiSimplexCategoryᵒᵖ) {k n : SemiSimplexCategoryᵒᵖ}
    (g h : k ⟶ splitJoinLevel w n) (h₁ : g ≫ splitJoinFirst w n = h ≫ splitJoinFirst w n)
    (h₂ : g ≫ splitJoinLast w n = h ≫ splitJoinLast w n) : g = h := by
  have key₁ : ∀ (g : k ⟶ splitJoinLevel w n) (i : Fin (n.unop.len + 1)),
      SemiSimplexCategory.homEquiv g.unop
        (Fin.castAdd (n := n.unop.len + 1) (w.unop.len + 1) i) =
      SemiSimplexCategory.homEquiv (g ≫ splitJoinFirst w n).unop i := by
    intro g i
    rfl
  have key₂ : ∀ (g : k ⟶ splitJoinLevel w n) (i : Fin (w.unop.len + 1)),
      SemiSimplexCategory.homEquiv g.unop
        (Fin.natAdd (m := w.unop.len + 1) (n.unop.len + 1) i) =
      SemiSimplexCategory.homEquiv (g ≫ splitJoinLast w n).unop i := by
    intro g i
    rfl
  have key : ∀ i : Fin ((n.unop.len + 1) + (w.unop.len + 1)),
      SemiSimplexCategory.homEquiv g.unop i = SemiSimplexCategory.homEquiv h.unop i := by
    intro i
    induction i using Fin.addCases with
    | left i => rw [key₁ g, key₁ h, h₁]
    | right i => rw [key₂ g, key₂ h, h₂]
  exact Quiver.Hom.unop_inj (SemiSimplexCategory.homEquiv.injective (DFunLike.ext _ _ key))

/-- Adding a block of vertices is functorial. -/
private def splitJoinFunctor (w : SemiSimplexCategoryᵒᵖ) :
    SemiSimplexCategoryᵒᵖ ⥤ SemiSimplexCategoryᵒᵖ where
  obj := splitJoinLevel w
  map r := splitJoinFace w r
  map_id n := by
    apply splitJoinLevel_hom_ext
    · rw [splitJoinFace_first, Category.comp_id, Category.id_comp]
    · rw [splitJoinFace_last, Category.id_comp]
  map_comp r r' := by
    apply splitJoinLevel_hom_ext
    · rw [splitJoinFace_first, Category.assoc, splitJoinFace_first,
        ← Category.assoc (splitJoinFace w r), splitJoinFace_first, Category.assoc]
    · rw [splitJoinFace_last, Category.assoc, splitJoinFace_last, splitJoinFace_last]

/-- A level with one vertex joined with itself is the level with two vertices. -/
private theorem exists_splitJoinLevel_edge (w m : SemiSimplexCategoryᵒᵖ) (hw : w.unop.len = 0)
    (hm : m.unop.len = 1) (r₀ r₁ : m ⟶ w)
    (h₀ : ∀ i, (SemiSimplexCategory.homEquiv r₀.unop i).val = 0)
    (h₁ : ∀ i, (SemiSimplexCategory.homEquiv r₁.unop i).val = 1) :
    ∃ (g : splitJoinLevel w w ⟶ m) (b : m ⟶ splitJoinLevel w w),
      b ≫ g = 𝟙 _ ∧ g ≫ b = 𝟙 _ ∧ b ≫ splitJoinFirst w w = r₀ ∧ b ≫ splitJoinLast w w = r₁ := by
  have hlen : (w.unop.len + 1) + (w.unop.len + 1) = m.unop.len + 1 := by omega
  let b : m ⟶ splitJoinLevel w w :=
    (SemiSimplexCategory.homEquiv (n := (splitJoinLevel w w).unop) (m := m.unop) |>.symm
      (Fin.castOrderIso hlen).toOrderEmbedding).op
  let g : splitJoinLevel w w ⟶ m :=
    (SemiSimplexCategory.homEquiv (n := m.unop) (m := (splitJoinLevel w w).unop) |>.symm
      (Fin.castOrderIso hlen.symm).toOrderEmbedding).op
  refine ⟨g, b, ?_, ?_, ?_, ?_⟩
  · apply Quiver.Hom.unop_inj
    apply SemiSimplexCategory.homEquiv.injective
    exact DFunLike.ext _ _ fun i => Fin.ext rfl
  · apply Quiver.Hom.unop_inj
    apply SemiSimplexCategory.homEquiv.injective
    exact DFunLike.ext _ _ fun i => Fin.ext rfl
  · apply Quiver.Hom.unop_inj
    apply SemiSimplexCategory.homEquiv.injective
    refine DFunLike.ext _ _ fun i => Fin.ext ?_
    refine Eq.trans ?_ (h₀ i).symm
    have hi : i.val < w.unop.len + 1 := i.isLt
    change i.val = 0
    omega
  · apply Quiver.Hom.unop_inj
    apply SemiSimplexCategory.homEquiv.injective
    refine DFunLike.ext _ _ fun i => Fin.ext ?_
    refine Eq.trans ?_ (h₁ i).symm
    have hi : i.val < w.unop.len + 1 := i.isLt
    change (w.unop.len + 1) + i.val = 1
    omega

/-- Split-chart join functor. For a lift `p` of the chart `W` over a total-site object `U` with
a section `σ`, adding a block of vertices is a functor of the level, and every lift of `W` over a
total-site object `C` gives a map from the chart of `C` to the joined level, naturally in `C`.
If two arrows `d₀, d₁` from an object `E` of degree one to `U` over the first and the second
vertex give the same restriction of `p`, then the join of `p` itself is the edge of `E` through
the universal point and its section point. -/
theorem relativeCechSplitJoinFunctor {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (U E : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
    (p : relativeCechEtaleLift hS f hf a U W) (σ : W.V ⟶ U.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V) (d₀ d₁ : E ⟶ U)
    (hU : U.obj.right.unop.len = 0) (hE : E.obj.right.unop.len = 1)
    (h₀ : ∀ i, (SemiSimplexCategory.homEquiv d₀.hom.right.unop i).val = 0)
    (h₁ : ∀ i, (SemiSimplexCategory.homEquiv d₁.hom.right.unop i).val = 1)
    (hedge : (relativeCechEtalePullbackRepresentable hS f hf a W).map d₀.op p =
      (relativeCechEtalePullbackRepresentable hS f hf a W).map d₁.op p) :
    ∃ (J : SemiSimplexCategoryᵒᵖ ⥤ SemiSimplexCategoryᵒᵖ) (ι : J ⟶ 𝟭 _)
      (v : J ⟶ (Functor.const _).obj U.obj.right)
      (q : ∀ (C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a)),
        relativeCechEtaleLift hS f hf a C W →
          (C.obj.left ⟶ (CechDiagram X hS f hf a).obj (J.obj C.obj.right))),
      (∀ C l, q C l ≫ (CechDiagram X hS f hf a).map (ι.app C.obj.right) = C.obj.hom) ∧
      (∀ C l, q C l ≫ (CechDiagram X hS f hf a).map (v.app C.obj.right) =
        l.liftedMap ≫ σ ≫ U.obj.hom) ∧
      (∀ {C C' : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a)} (r : C ⟶ C')
          (l' : relativeCechEtaleLift hS f hf a C' W),
        q C ((relativeCechEtalePullbackRepresentable hS f hf a W).map r.op l') ≫
          (CechDiagram X hS f hf a).map (J.map r.hom.right) = r.hom.left ≫ q C' l') ∧
      ∃ g : J.obj U.obj.right ⟶ E.obj.right,
        g ≫ d₀.hom.right = ι.app U.obj.right ∧ g ≫ d₁.hom.right = v.app U.obj.right ∧
        ∀ s : U.obj.left ⟶ E.obj.left, s ≫ d₀.hom.left = 𝟙 _ →
          s ≫ d₁.hom.left = p.liftedMap ≫ σ →
          q U p ≫ (CechDiagram X hS f hf a).map g = s ≫ E.obj.hom := by
  choose q hfirst hlast harrows huniq using
    fun (C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
      (l : relativeCechEtaleLift hS f hf a C W) =>
    splitJoin_exists hS f hf a W U p σ hσ C l
  obtain ⟨g, b, hbg, hgb, hb₀, hb₁⟩ := exists_splitJoinLevel_edge U.obj.right E.obj.right hU hE
    d₀.hom.right d₁.hom.right h₀ h₁
  refine ⟨splitJoinFunctor U.obj.right,
    { app := fun n => splitJoinFirst U.obj.right n
      naturality := fun _ _ r => splitJoinFace_first _ r },
    { app := fun n => splitJoinLast U.obj.right n
      naturality := fun _ _ r => (splitJoinFace_last _ r).trans (Category.comp_id _).symm },
    q, hfirst, hlast, ?_, g, ?_, ?_, ?_⟩
  · intro C C' r l'
    apply InducedCategory.hom_ext
    ext T x
    exact huniq C' l' T _ _ (splitJoin_natural hS f hf a W U p σ hσ r l' T x _
      (harrows C _ T x))
  · change g ≫ d₀.hom.right = splitJoinFirst U.obj.right U.obj.right
    rw [← hb₀, ← Category.assoc, hgb, Category.id_comp]
  · change g ≫ d₁.hom.right = splitJoinLast U.obj.right U.obj.right
    rw [← hb₁, ← Category.assoc, hgb, Category.id_comp]
  · intro s hs₀ hs₁
    have hq : (s ≫ E.obj.hom) ≫ (CechDiagram X hS f hf a).map b = q U p := by
      apply InducedCategory.hom_ext
      ext T x
      exact huniq U p T x _ (splitJoinEdge hS f hf a W U E p σ hσ d₀ d₁ hedge s hs₀ hs₁ b
        hb₀ hb₁ T x)
    change q U p ≫ (CechDiagram X hS f hf a).map g = s ≫ E.obj.hom
    rw [← hq, Category.assoc, ← CategoryTheory.Functor.map_comp, hbg,
      CategoryTheory.Functor.map_id, Category.comp_id]

end HodgeAtoms.Stack
