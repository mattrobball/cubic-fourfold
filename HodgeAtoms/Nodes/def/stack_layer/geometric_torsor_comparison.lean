module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.pullback_smul
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
import HodgeAtoms.Nodes.«def».stack_layer.shrink_homs_comparison
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.trivial_torsor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.site_equivalence_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack.api
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous

/-!
# Geometric torsors and sheaf torsors

Let `X` be a site equivalent to the big fppf site of a scheme `S`, and `d : A ⟶ B` a morphism of
abelian sheaves on `X` whose sections are the points of a group `G` over `S` acting on `V` by
`b ↦ d a + b`. Sending a geometric torsor to its sheaf of points gives an equivalence from the
quotient stack `[V/G]` to the stack `[B/A]` of sheaf torsors, compatible with the actions, the maps
to `V` and restriction. The only result meant for use elsewhere is
`exists_geometric_torsor_comparison`; everything else is internal to this file.
-/


universe w u₁ v₁ u

open CategoryTheory Opposite AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A sheaf torsor from a natural simply transitive additive action on a locally nonempty sheaf. -/
noncomputable def torsorOfSimplyTransitive {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {A : Sheaf J AddCommGrpCat.{w}} (carrier : Sheaf J (Type w))
    (act : ∀ X : C, A.obj.obj (op X) → carrier.obj.obj (op X) → carrier.obj.obj (op X))
    (act_natural : ∀ {X Y : C} (f : X ⟶ Y) (a : A.obj.obj (op Y)) (p : carrier.obj.obj (op Y)),
      carrier.obj.map f.op (act Y a p) = act X (A.obj.map f.op a) (carrier.obj.map f.op p))
    (act_zero : ∀ (X : C) (p : carrier.obj.obj (op X)), act X 0 p = p)
    (act_add : ∀ (X : C) (a b : A.obj.obj (op X)) (p : carrier.obj.obj (op X)),
      act X (a + b) p = act X a (act X b p))
    (act_unique : ∀ (X : C) (p q : carrier.obj.obj (op X)), ∃! a, act X a p = q)
    (nonempty : J.CoversTop fun U : {U : C // Nonempty (carrier.obj.obj (op U))} ↦ U.val) :
    Sheaf.Torsor ((abelianSheafToGrpSheaf J).obj A) where
  sheaf := carrier
  mulAction U :=
    { smul g p := act U.unop ((abelianSheafToGrpSheafObjEquiv A U).symm g).toAdd p
      one_smul p := by
        change act U.unop ((abelianSheafToGrpSheafObjEquiv A U).symm 1).toAdd p = p
        rw [map_one, toAdd_one]
        exact act_zero U.unop p
      mul_smul g h p := by
        change act U.unop ((abelianSheafToGrpSheafObjEquiv A U).symm (g * h)).toAdd p = _
        rw [map_mul, toAdd_mul]
        exact act_add U.unop _ _ p }
  map_smul U V f g p := by
    change carrier.obj.map f (act U.unop ((abelianSheafToGrpSheafObjEquiv A U).symm g).toAdd p) =
      act V.unop ((abelianSheafToGrpSheafObjEquiv A V).symm
        (((abelianSheafToGrpSheaf J).obj A).obj.map f g)).toAdd (carrier.obj.map f p)
    obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A U).surjective g
    rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv, MulEquiv.symm_apply_apply,
      MulEquiv.symm_apply_apply, toAdd_ofAdd]
    exact act_natural f.unop _ p
  coversTop := nonempty
  bijective U := by
    refine ⟨fun ⟨a, p⟩ ⟨b, q⟩ h => ?_, fun ⟨q, p⟩ => ?_⟩
    · obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h
      have hab := (act_unique U.unop p
        (act U.unop ((abelianSheafToGrpSheafObjEquiv A U).symm a).toAdd p)).unique rfl h1.symm
      exact Prod.ext ((abelianSheafToGrpSheafObjEquiv A U).symm.injective
        (Multiplicative.toAdd.injective hab)) rfl
    · obtain ⟨a, ha, -⟩ := act_unique U.unop p q
      refine ⟨(abelianSheafToGrpSheafObjEquiv A U (Multiplicative.ofAdd a), p), Prod.ext ?_ rfl⟩
      change act U.unop ((abelianSheafToGrpSheafObjEquiv A U).symm
        (abelianSheafToGrpSheafObjEquiv A U (Multiplicative.ofAdd a))).toAdd p = q
      rw [MulEquiv.symm_apply_apply, toAdd_ofAdd]
      exact ha

section Torsor

variable {S : Scheme.{u}} {G T E : Over S} [GrpObj G] [ModObj G E]

/-- A point of the group times a point of the torsor lies over the same point of the base. -/
theorem IsFppfGTorsor.smul_comp (π : E ⟶ T) [h : IsFppfGTorsor (G := G) π]
    {Z : Over S} (m : Z ⟶ G) (s : Z ⟶ E) : (m • s) ≫ π = s ≫ π := by
  rw [Hom.smul_def, Category.assoc, h.actOver, lift_snd_assoc]

end Torsor

/-- A sieve of arrows which lift to a given fppf covering, for the topology induced along an
equivalence with the big fppf slice site. -/
theorem exists_sieve_lift_of_fppf {S : Scheme.{u}} {X : Type u₁} [Category.{v₁} X]
    {J : GrothendieckTopology X} (H : X ⥤ Over S) [H.IsEquivalence]
    (hJ : H.inducedTopology (GrothendieckTopology.over Scheme.fppfTopology S) = J) (Y : X) {E : Over S}
    (p : E ⟶ H.obj Y) [Flat p.left] [Surjective p.left] [LocallyOfFinitePresentation p.left] :
    ∃ R ∈ J Y, ∀ ⦃Y' : X⦄ (f : Y' ⟶ Y), R f → ∃ k : H.obj Y' ⟶ E, k ≫ p = H.map f := by
  subst hJ
  have hp : Sieve.generate (Presieve.singleton p) ∈ (GrothendieckTopology.over Scheme.fppfTopology S) (H.obj Y) := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_generate]
    refine GrothendieckTopology.superset_covering _ ?_
      (Precoverage.generate_mem_toGrothendieck p.left.singleton_mem_fppfPrecoverage)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨⟩
    exact Sieve.le_generate _ _ _
      ⟨_, p, 𝟙 _, Presieve.singleton.mk, (Category.id_comp _).symm⟩
  have : H.IsCocontinuous (H.inducedTopology (GrothendieckTopology.over Scheme.fppfTopology S))
    (GrothendieckTopology.over Scheme.fppfTopology S) := inferInstance
  refine ⟨_, H.cover_lift _ _ hp, fun Y' f hf => ?_⟩
  obtain ⟨Z, h, g, hg, e⟩ := hf
  cases hg
  exact ⟨h, e⟩

section Points

variable {S : Scheme.{u}} {X : Type u₁} [Category.{v₁} X] {J : GrothendieckTopology X}

/-- A morphism of abelian sheaves `d : A ⟶ B` on a site equivalent to the big fppf site of `S`,
together with an identification of its sections with the points of a group `G` over `S` acting on
`V`: `A` is the group of points of `G`, `B` the set of points of `V`, and `d a + b` is the
translate of `b` by `a`. -/
@[blueprint "translation_model"]
public structure TranslationModel (H : X ⥤ Over S) {A B : Sheaf J AddCommGrpCat.{u}} (d : A ⟶ B)
    (G V : Over S) [GrpObj G] [ModObj G V] where
  /-- Sections of `A` are points of `G`. -/
  grp (Y : X) : A.obj.obj (op Y) ≃ (H.obj Y ⟶ G)
  /-- Sections of `B` are points of `V`. -/
  pt (Y : X) : B.obj.obj (op Y) ≃ (H.obj Y ⟶ V)
  /-- Restriction of sections of `A` is composition of points. -/
  grp_map {Y Z : X} (f : Y ⟶ Z) (a : A.obj.obj (op Z)) :
    grp Y (A.obj.map f.op a) = H.map f ≫ grp Z a
  /-- Restriction of sections of `B` is composition of points. -/
  pt_map {Y Z : X} (f : Y ⟶ Z) (b : B.obj.obj (op Z)) :
    pt Y (B.obj.map f.op b) = H.map f ≫ pt Z b
  /-- Addition of sections of `A` is multiplication of points. -/
  grp_add (Y : X) (a b : A.obj.obj (op Y)) : grp Y (a + b) = grp Y a * grp Y b
  /-- Translation of sections of `B` is the action on points. -/
  pt_add (Y : X) (a : A.obj.obj (op Y)) (b : B.obj.obj (op Y)) :
    pt Y (d.hom.app (op Y) a + b) = grp Y a • pt Y b

theorem TranslationModel.grp_zero {H : X ⥤ Over S} {A B : Sheaf J AddCommGrpCat.{u}} {d : A ⟶ B}
    {G V : Over S} [GrpObj G] [ModObj G V] (M : TranslationModel H d G V) (Y : X) :
    M.grp Y 0 = 1 := by
  have h := M.grp_add Y 0 0
  rw [add_zero] at h
  let : Group (H.obj Y ⟶ G) := Hom.group
  exact (mul_eq_left (a := M.grp Y 0)).1 h.symm

/-- A natural family of maps on the points of an essentially surjective full functor comes from a
unique morphism. -/
theorem existsUnique_hom_of_points {D : Type*} [Category* D] {Y : Type*} [Category* Y] (K : Y ⥤ D)
    [K.EssSurj] [K.Full] {P Q : D} (φ : ∀ W, (K.obj W ⟶ P) → (K.obj W ⟶ Q))
    (hφ : ∀ {W W'} (f : W ⟶ W') (s : K.obj W' ⟶ P), φ W (K.map f ≫ s) = K.map f ≫ φ W' s) :
    ∃! v : P ⟶ Q, ∀ W s, φ W s = s ≫ v := by
  let e := K.objObjPreimageIso P
  refine ⟨e.inv ≫ φ _ e.hom, fun W s => ?_, fun v hv => ?_⟩
  · obtain ⟨t, ht⟩ := K.map_surjective (s ≫ e.inv)
    have hs : s = K.map t ≫ e.hom := by rw [ht, Category.assoc, e.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, ← ht, ← hφ, ← hs]
  · rw [hv, Iso.inv_hom_id_assoc]

/-- A morphism is equivariant as soon as it is on the points of an essentially surjective
functor. -/
theorem isModHom_of_points {G E E' : Over S} [GrpObj G] [ModObj G E] [ModObj G E']
    (H : X ⥤ Over S) [H.EssSurj] (v : E ⟶ E')
    (h : ∀ (Y : X) (m : H.obj Y ⟶ G) (s : H.obj Y ⟶ E), (m • s) ≫ v = m • (s ≫ v)) :
    IsModHom G v where
  smul_hom := by
    let e := H.objObjPreimageIso (G ⊗ E)
    have h1 := h _ (e.hom ≫ fst G E) (e.hom ≫ snd G E)
    rw [← cancel_epi e.hom]
    simp only [Hom.smul_def] at h1
    have h2 : lift (e.hom ≫ fst G E) (e.hom ≫ snd G E) = e.hom := by ext1 <;> simp
    have h3 : lift (e.hom ≫ fst G E) ((e.hom ≫ snd G E) ≫ v) = e.hom ≫ G ◁ v := by ext1 <;> simp
    rw [h2, h3] at h1
    simpa using h1

variable (H : X ⥤ Over S) [H.IsEquivalence]
  (hJ : H.inducedTopology (GrothendieckTopology.over Scheme.fppfTopology S) = J)

/-- The sheaf of points over `U` of a morphism `π : E ⟶ H U`. -/
noncomputable def pointsSheaf {U : X} {E : Over S} (π : E ⟶ H.obj U) : Sheaf (J.over U) (Type u) :=
  ⟨(Over.post H).op ⋙ yoneda.obj (Over.mk π), by
    subst hJ
    have : H.IsContinuous (H.inducedTopology (GrothendieckTopology.over Scheme.fppfTopology S))
      (GrothendieckTopology.over Scheme.fppfTopology S) := inferInstance
    have := Stacks.CategoryTheory.Functor.isContinuous_overPost
      (H.inducedTopology (GrothendieckTopology.over Scheme.fppfTopology S))
      (GrothendieckTopology.over Scheme.fppfTopology S) H U
    exact (Over.post H).op_comp_isSheaf _
      ((GrothendieckTopology.over Scheme.fppfTopology S).over (H.obj U))
      ⟨yoneda.obj (Over.mk π), (isSheaf_iff_isSheaf_of_type _ _).2
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)⟩⟩

variable {H} {A B : Sheaf J AddCommGrpCat.{u}} {d : A ⟶ B} {G V : Over S} [GrpObj G] [ModObj G V]
  (M : TranslationModel H d G V)

/-- The morphism to the total space underlying a point over `W`. -/
abbrev pointLeft {U : X} {E : Over S} {π : E ⟶ H.obj U} {W : Over U}
    (s : (Over.post H).obj W ⟶ Over.mk π) : H.obj W.left ⟶ E := s.left

/-- The translate of a point of a torsor by a section of `A`. -/
noncomputable def pointsAct {U : X} {E : Over S} [ModObj G E] (π : E ⟶ H.obj U)
    [IsFppfGTorsor (G := G) π] (W : Over U) (a : A.obj.obj (op W.left))
    (s : (Over.post H).obj W ⟶ Over.mk π) : (Over.post H).obj W ⟶ Over.mk π :=
  Over.homMk (M.grp W.left a • pointLeft s)
    ((IsFppfGTorsor.smul_comp π _ _).trans (Over.w s))

/-- The sheaf torsor of points of an fppf torsor. -/
noncomputable def pointsTorsor {U : X} {E : Over S} [ModObj G E] (π : E ⟶ H.obj U)
    [h : IsFppfGTorsor (G := G) π] :
    Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)) :=
  torsorOfSimplyTransitive (A := A.over U) (pointsSheaf H hJ π) (pointsAct M π)
    (fun {W W'} f a s => by
      apply Over.OverMorphism.ext
      change H.map f.left ≫ (M.grp W'.left a • pointLeft s) =
        M.grp W.left (A.obj.map f.left.op a) • (H.map f.left ≫ pointLeft s)
      refine (ModObj.comp_smul _ _ _).trans ?_
      exact congrArg (· • (H.map f.left ≫ pointLeft s)) (M.grp_map f.left a).symm)
    (fun W s => by
      apply Over.OverMorphism.ext
      refine (congrArg (· • pointLeft s) (M.grp_zero W.left)).trans ?_
      exact one_smul _ _)
    (fun W a b s => by
      apply Over.OverMorphism.ext
      refine (congrArg (· • pointLeft s) (M.grp_add W.left a b)).trans ?_
      exact mul_smul _ _ _)
    (fun W s t => by
      obtain ⟨m, hm, hu⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) π
        (pointLeft s) (pointLeft t)
        ((Over.w s).trans (Over.w t).symm)
      refine ⟨(M.grp W.left).symm m, ?_, fun a ha => ?_⟩
      · apply Over.OverMorphism.ext
        refine Eq.trans ?_ hm
        exact congrArg (· • pointLeft s) ((M.grp W.left).apply_symm_apply m)
      · refine (Equiv.eq_symm_apply _).2 ?_
        exact hu _ (congrArg (fun k : (Over.post H).obj W ⟶ Over.mk π => k.left) ha))
    (fun W => by
      have := h.isFlat
      have := h.isSurjective
      have := h.locallyOfFinitePresentation
      obtain ⟨R, hR, hl⟩ := exists_sieve_lift_of_fppf H hJ U π
      rw [GrothendieckTopology.mem_over_iff]
      refine GrothendieckTopology.superset_covering _ ?_ (J.pullback_stable W.hom hR)
      intro Y f hf
      obtain ⟨k, hk⟩ := hl _ hf
      rw [Sieve.overEquiv_iff]
      exact ⟨⟨Over.mk (f ≫ W.hom), ⟨Over.homMk k hk⟩⟩, ⟨𝟙 _⟩⟩)

/-- The object of the quotient of abelian sheaves given by the points of an object of the geometric
quotient. -/
noncomputable def pointsObj {U : X} (x : QuotientStackObj G V (H.obj U)) :
    sliceQuotientObjects J A B d U where
  torsor := pointsTorsor hJ M x.π
  toB W s := (M.pt W.left).symm
    (pointLeft (π := x.π) (W := W) s ≫ x.eps)
  toB_natural {W W'} f s := by
    apply (M.pt W.left).injective
    refine (M.pt_map f.left _).trans ?_
    refine (congrArg (H.map f.left ≫ ·) ((M.pt W'.left).apply_symm_apply _)).trans ?_
    refine Eq.trans ?_ ((M.pt W.left).apply_symm_apply _).symm
    exact (Category.assoc _ _ _).symm
  equivariant W a s := by
    apply (M.pt W.left).injective
    refine ((M.pt W.left).apply_symm_apply _).trans ?_
    refine Eq.trans ?_ (M.pt_add W.left a _).symm
    refine Eq.trans ?_ (congrArg (M.grp W.left a • ·) ((M.pt W.left).apply_symm_apply _).symm)
    refine Eq.trans ?_ (IsModHom.map_smul x.eps (M.grp W.left a)
      (pointLeft (π := x.π) (W := W) s))
    refine congrArg (fun a' : A.obj.obj (op W.left) =>
      (M.grp W.left a' • pointLeft (π := x.π) (W := W) s)
        ≫ x.eps) ?_
    exact congrArg Multiplicative.toAdd
      ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).symm_apply_apply (Multiplicative.ofAdd a))

theorem pointsObj_smul {U : X} (x : QuotientStackObj G V (H.obj U)) (W : Over U)
    (a : A.obj.obj (op W.left)) (s : (Over.post H).obj W ⟶ Over.mk x.π) :
    (@HSMul.hSMul _ ((pointsObj hJ M x).torsor.sheaf.obj.obj (op W)) _ instHSMul
      (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a)) s) =
      pointsAct M x.π W a s :=
  congrArg (fun a' : A.obj.obj (op W.left) => pointsAct M x.π W a' s)
    (congrArg Multiplicative.toAdd
      ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).symm_apply_apply (Multiplicative.ofAdd a)))

/-- The map on points of a morphism of the geometric quotient. -/
noncomputable def pointsHom {U : X} {x y : QuotientStackObj G V (H.obj U)} (f : x ⟶ y) :
    pointsObj hJ M x ⟶ pointsObj hJ M y where
  toIso := asIso (X := (pointsObj hJ M x).torsor) (Y := (pointsObj hJ M y).torsor)
    ⟨⟨Functor.whiskerLeft (Over.post H).op
        (yoneda.map (Over.homMk f.u f.overT : Over.mk x.π ⟶ Over.mk y.π))⟩,
      fun W g s => by
        apply Over.OverMorphism.ext
        exact IsModHom.map_smul (M := G) f.u _ (pointLeft (π := x.π) (W := W.unop) s)⟩
  compatible W s := by
    refine congrArg (M.pt W.left).symm ?_
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg ((s : (Over.post H).obj W ⟶ Over.mk x.π).left ≫ ·) f.commutes

/-- Morphisms of the quotient of abelian sheaves are equal when they agree on sections. -/
theorem quotientIso_ext_app {C : Type u₁} [Category.{v₁} C] {K : GrothendieckTopology C}
    {A B : Sheaf K AddCommGrpCat.{w}} {d : A ⟶ B} {x y : QuotientObject K A B d} (f g : x ⟶ y)
    (h : ∀ W p, f.toIso.hom.hom.hom.app (op W) p = g.toIso.hom.hom.hom.app (op W) p) : f = g := by
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.hom_ext
  ext W p
  exact h W.unop p

/-- The functor sending a geometric torsor to its sheaf of points. -/
noncomputable def pointsFunctor (U : X) :
    QuotientStackObj G V (H.obj U) ⥤ sliceQuotientObjects J A B d U where
  obj := pointsObj hJ M
  map := pointsHom hJ M
  map_id x := quotientIso_ext_app _ _ fun W s =>
    Over.OverMorphism.ext (Category.comp_id (s : (Over.post H).obj W ⟶ Over.mk x.π).left)
  map_comp {x _ _} f g := quotientIso_ext_app _ _ fun W s =>
    Over.OverMorphism.ext (Category.assoc (pointLeft (π := x.π) (W := W) s) f.u g.u).symm

theorem pointsFunctor_faithful (U : X) : (pointsFunctor hJ M U).Faithful where
  map_injective {x y} f g hfg := by
    obtain ⟨v, -, hv⟩ := existsUnique_hom_of_points (Over.post (X := U) H)
      (P := Over.mk x.π) (Q := Over.mk y.π)
      (fun W s => s ≫ (Over.homMk f.u f.overT : Over.mk x.π ⟶ Over.mk y.π))
      (fun _ _ => Category.assoc _ _ _)
    have h1 := hv (Over.homMk f.u f.overT) fun _ _ => rfl
    have h2 := hv (Over.homMk g.u g.overT) fun W s =>
      congrArg (fun k : pointsObj hJ M x ⟶ pointsObj hJ M y => k.toIso.hom.hom.hom.app (op W) s) hfg
    exact QuotientStackHom.ext (congrArg (fun k => k.left) (h1.trans h2.symm))

theorem pointsFunctor_full (U : X) : (pointsFunctor hJ M U).Full where
  map_surjective {x y} φ := by
    let a : ∀ W : Over U, ((Over.post H).obj W ⟶ Over.mk x.π) → ((Over.post H).obj W ⟶ Over.mk y.π) :=
      fun W s => φ.toIso.hom.hom.hom.app (op W) s
    let b : ∀ W : Over U, ((Over.post H).obj W ⟶ Over.mk y.π) → ((Over.post H).obj W ⟶ Over.mk x.π) :=
      fun W s => φ.toIso.inv.hom.hom.app (op W) s
    have ha : ∀ {W W'} (f : W ⟶ W') s, a W ((Over.post H).map f ≫ s) = (Over.post H).map f ≫ a W' s :=
      fun f s => ConcreteCategory.congr_hom (φ.toIso.hom.hom.hom.naturality f.op) s
    have hb : ∀ {W W'} (f : W ⟶ W') s, b W ((Over.post H).map f ≫ s) = (Over.post H).map f ≫ b W' s :=
      fun f s => ConcreteCategory.congr_hom (φ.toIso.inv.hom.hom.naturality f.op) s
    have hab : ∀ W s, b W (a W s) = s := fun W s =>
      congrArg (fun k : (pointsObj hJ M x).torsor ⟶ (pointsObj hJ M x).torsor =>
        k.hom.hom.app (op W) s) φ.toIso.hom_inv_id
    have hba : ∀ W s, a W (b W s) = s := fun W s =>
      congrArg (fun k : (pointsObj hJ M y).torsor ⟶ (pointsObj hJ M y).torsor =>
        k.hom.hom.app (op W) s) φ.toIso.inv_hom_id
    obtain ⟨v, hv, -⟩ := existsUnique_hom_of_points (Over.post (X := U) H) a ha
    obtain ⟨v', hv', -⟩ := existsUnique_hom_of_points (Over.post (X := U) H) b hb
    have hvv' : v ≫ v' = 𝟙 _ := by
      refine (existsUnique_hom_of_points (Over.post (X := U) H) (fun _ s => s)
        (fun _ _ => rfl)).unique (fun W s => ?_) (fun W s => (Category.comp_id s).symm)
      rw [← Category.assoc, ← hv, ← hv', hab]
    have hv'v : v' ≫ v = 𝟙 _ := by
      refine (existsUnique_hom_of_points (Over.post (X := U) H) (fun _ s => s)
        (fun _ _ => rfl)).unique (fun W s => ?_) (fun W s => (Category.comp_id s).symm)
      rw [← Category.assoc, ← hv', ← hv, hba]
    refine ⟨{ u := v.left, overT := Over.w v, isIso := ?_, equivariant := ?_, commutes := ?_ }, ?_⟩
    · exact ⟨v'.left, congrArg (fun k => k.left) hvv', congrArg (fun k => k.left) hv'v⟩
    · refine isModHom_of_points H _ fun Y m s => ?_
      let W : Over U := Over.mk (H.preimage (s ≫ x.π))
      let s' : (Over.post H).obj W ⟶ Over.mk x.π := Over.homMk s (H.map_preimage _).symm
      have h1 := φ.toIso.hom.map_smul (op W) (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
        (Multiplicative.ofAdd ((M.grp Y).symm m))) s'
      have h2 : a W (pointsAct M x.π W ((M.grp Y).symm m) s') =
          pointsAct M y.π W ((M.grp Y).symm m) (a W s') := by
        refine Eq.trans ?_ (h1.trans (pointsObj_smul hJ M y W _ _))
        exact congrArg (a W) (pointsObj_smul hJ M x W _ _).symm
      rw [hv, hv] at h2
      have h3 := congrArg (fun k => k.left) h2
      have h4 : (M.grp Y ((M.grp Y).symm m) • s) ≫ v.left =
        M.grp Y ((M.grp Y).symm m) • (s ≫ v.left : H.obj Y ⟶ y.E) := h3
      rwa [Equiv.apply_symm_apply] at h4
    · let e := H.objObjPreimageIso x.E
      let W : Over U := Over.mk (H.preimage (e.hom ≫ x.π))
      let s' : (Over.post H).obj W ⟶ Over.mk x.π := Over.homMk e.hom (H.map_preimage _).symm
      have h1 := φ.compatible W s'
      have h2 : (M.pt W.left).symm ((a W s').left ≫ y.eps) =
        (M.pt W.left).symm (e.hom ≫ x.eps) := h1
      rw [hv] at h2
      have h3 : (e.hom ≫ v.left) ≫ y.eps = e.hom ≫ x.eps := (M.pt W.left).symm.injective h2
      rwa [Category.assoc, cancel_epi] at h3
    · exact quotientIso_ext_app _ _ fun W s => (hv W s).symm

end Points

/-- The morphism of total spaces of a morphism of the geometric quotient. -/
abbrev homU {S : Scheme.{u}} {G V T : Over S} [GrpObj G] [ModObj G V]
    {x y : QuotientStackObj G V T} (f : x ⟶ y) : x.E ⟶ y.E := QuotientStackHom.u f

/-- The 2-cells of the quotient stack commute with the projections to the total space. -/
theorem quotientSlice_map₂_fst {S : Scheme.{u}} {G V : Over S} [GrpObj G] [ModObj G V]
    {T T' : LocallyDiscrete (Over S)ᵒᵖ} {f g : T ⟶ T'} (c : f ⟶ g)
    (x : QuotientStackObj G V T.as.unop) :
    homU (x := QuotientStack.pullbackObj f.as.unop x) (y := QuotientStack.pullbackObj g.as.unop x)
      (((quotientSlice G V).map₂ c).toNatTrans.app x) ≫ pullback.fst x.π g.as.unop =
        pullback.fst x.π f.as.unop := by
  obtain rfl : f = g := LocallyDiscrete.eq_of_hom c
  obtain rfl : c = 𝟙 f := Subsingleton.elim _ _
  rw [PrelaxFunctor.map₂_id]
  exact Category.id_comp _

section Pullback

variable {S : Scheme.{u}} {X : Type u₁} [Category.{v₁} X] {J : GrothendieckTopology X}
  {H : X ⥤ Over S} [H.IsEquivalence]
  (hJ : H.inducedTopology (GrothendieckTopology.over Scheme.fppfTopology S) = J)
  {A B : Sheaf J AddCommGrpCat.{u}} {d : A ⟶ B} {G V : Over S} [GrpObj G] [ModObj G V]
  (M : TranslationModel H d G V)

/-- The projection of a pulled back torsor to the torsor is equivariant on points. -/
theorem smul_pullback_fst {T T' Z : Over S} (t : T' ⟶ T) (x : QuotientStackObj G V T) (m : Z ⟶ G)
    (s : Z ⟶ (QuotientStack.pullbackObj t x).E) :
    (m • s) ≫ pullback.fst x.π t = m • (s ≫ pullback.fst x.π t) := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (lift m s ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine congrArg (· ≫ γ[G, x.E]) ?_
  exact lift_whiskerLeft _ _ _

/-- The point of a torsor underlying a point of its pullback. -/
noncomputable def pointsFst {U U' : X} (g : U' ⟶ U) (x : QuotientStackObj G V (H.obj U)) (W : Over U')
    (s : (Over.post H).obj W ⟶ Over.mk (QuotientStack.pullbackObj (H.map g) x).π) :
    (Over.post H).obj ((Over.map g).obj W) ⟶ Over.mk x.π :=
  Over.homMk (pointLeft (π := (QuotientStack.pullbackObj (H.map g) x).π) s ≫
      pullback.fst x.π (H.map g)) (by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (pointLeft (π := (QuotientStack.pullbackObj (H.map g) x).π) s ≫ ·)
      pullback.condition).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ H.map g) (Over.w s)).trans ?_
    exact (H.map_comp _ _).symm)

/-- The points of a pulled back torsor are the points of the torsor over the restricted object. -/
noncomputable def pointsPullbackHom {U U' : X} (g : U' ⟶ U) (x : QuotientStackObj G V (H.obj U)) :
    pointsObj hJ M (QuotientStack.pullbackObj (H.map g) x) ⟶
      (QuotientObject.pullbackFunctor J A B d g).obj (pointsObj hJ M x) where
  toIso := asIso (X := (pointsObj hJ M (QuotientStack.pullbackObj (H.map g) x)).torsor)
    (Y := ((QuotientObject.pullbackFunctor J A B d g).obj (pointsObj hJ M x)).torsor)
    ⟨⟨{ app := fun W => ↾(pointsFst g x W.unop)
        naturality := fun W W' f => by
          ext s
          exact Over.OverMorphism.ext (Category.assoc _ _ _) }⟩,
      fun W a s => by
        obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U') W).surjective a
        refine (congrArg (pointsFst g x W.unop) (pointsObj_smul hJ M _ W.unop a.toAdd s)).trans ?_
        refine Eq.trans ?_ (Torsor.pullback_smul J A g (pointsObj hJ M x).torsor W.unop a.toAdd
          (pointsFst g x W.unop s)).symm
        refine Eq.trans ?_ (pointsObj_smul hJ M x ((Over.map g).obj W.unop) a.toAdd
          (pointsFst g x W.unop s)).symm
        exact Over.OverMorphism.ext (smul_pullback_fst _ _ _ _)⟩
  compatible W s := congrArg (M.pt W.left).symm (Category.assoc _ _ _)

/-- Passing to points commutes with restriction. -/
noncomputable def pointsPullbackIso {U U' : X} (g : U' ⟶ U) :
    QuotientStack.pullbackFunctor (H.map g) ⋙ pointsFunctor hJ M U' ≅
      pointsFunctor hJ M U ⋙ QuotientObject.pullbackFunctor J A B d g :=
  NatIso.ofComponents (fun x => asIso (X := pointsObj hJ M (QuotientStack.pullbackObj (H.map g) x))
    (Y := (QuotientObject.pullbackFunctor J A B d g).obj (pointsObj hJ M x))
    (pointsPullbackHom hJ M g x)) (fun {x y} f => by
    refine quotientIso_ext_app _ _ fun W s => Over.OverMorphism.ext ?_
    change (pointLeft (π := (QuotientStack.pullbackObj (H.map g) x).π) s ≫
        homU (QuotientStack.pullbackHom (H.map g) f)) ≫ pullback.fst y.π (H.map g) =
      (pointLeft (π := (QuotientStack.pullbackObj (H.map g) x).π) s ≫
        pullback.fst x.π (H.map g)) ≫ homU f
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (pointLeft (π := (QuotientStack.pullbackObj (H.map g) x).π) s ≫ ·)
      (pullback.lift_fst _ _ _))

/-- The geometric quotient stack on the site. -/
noncomputable abbrev geometricQuotient (H : X ⥤ Over S) (G V : Over S) [GrpObj G] [ModObj G V] :
    LocallyDiscrete Xᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  H.op.toPseudofunctor.comp (quotientSlice G V)

omit [H.IsEquivalence] in
theorem geometricQuotient_mapId_u (U : X) (x : QuotientStackObj G V (H.obj U)) :
    homU (x := QuotientStack.pullbackObj (H.map (𝟙 U)) x) (y := x)
      (((geometricQuotient H G V).mapId ⟨op U⟩).hom.toNatTrans.app x) =
        pullback.fst x.π (H.map (𝟙 U)) := by
  exact quotientSlice_map₂_fst (G := G) (V := V) (f := (H.map (𝟙 U)).op.toLoc) (g := 𝟙 _)
    (H.op.toPseudofunctor.mapId ⟨op U⟩).hom x

theorem comp_four_eq {D : Type*} [Category* D] {P Q R T E : D} (c : P ⟶ Q) (i : Q ⟶ R)
    (p : R ⟶ T) (q : T ⟶ E) (r : Q ⟶ E) (t : P ⟶ E) (hi : (i ≫ p) ≫ q = r) (hc : c ≫ r = t) :
    ((c ≫ i) ≫ p) ≫ q = t := by
  rw [← hc, ← hi]
  simp only [Category.assoc]

omit [H.IsEquivalence] in
theorem geometricQuotient_mapComp_u {U U' U'' : X} (f : U' ⟶ U) (g : U'' ⟶ U')
    (x : QuotientStackObj G V (H.obj U)) :
    (homU (x := QuotientStack.pullbackObj (H.map (g ≫ f)) x)
        (y := QuotientStack.pullbackObj (H.map g) (QuotientStack.pullbackObj (H.map f) x))
        (((geometricQuotient H G V).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) ≫
      pullback.fst (QuotientStack.pullbackObj (H.map f) x).π (H.map g)) ≫
        pullback.fst x.π (H.map f) = pullback.fst x.π (H.map (g ≫ f)) := by
  let c := homU (x := QuotientStack.pullbackObj (H.map (g ≫ f)) x)
    (y := QuotientStack.pullbackObj (H.map g ≫ H.map f) x)
    (((quotientSlice G V).map₂
      (H.op.toPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom).toNatTrans.app x)
  have hc : c ≫ pullback.fst x.π (H.map g ≫ H.map f) = pullback.fst x.π (H.map (g ≫ f)) :=
    quotientSlice_map₂_fst (G := G) (V := V) (f := (H.map (g ≫ f)).op.toLoc)
      (g := (H.map g ≫ H.map f).op.toLoc)
      (H.op.toPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom x
  have hi : ((pullbackLeftPullbackSndIso x.π (H.map f) (H.map g)).inv ≫
      pullback.fst (pullback.snd x.π (H.map f)) (H.map g)) ≫ pullback.fst x.π (H.map f) =
        pullback.fst x.π (H.map g ≫ H.map f) := by
    rw [Category.assoc, pullbackLeftPullbackSndIso_inv_fst]
  exact comp_four_eq c (pullbackLeftPullbackSndIso x.π (H.map f) (H.map g)).inv _ _ _ _ hi hc

/-- Two objects of the quotient of abelian sheaves which have sections with the same image over a
terminal object are isomorphic. -/
theorem quotientObject_nonempty_iso {C : Type u₁} [Category.{v₁} C] {K : GrothendieckTopology C}
    {A B : Sheaf K AddCommGrpCat.{w}} {d : A ⟶ B} {x y : QuotientObject K A B d} {T : C}
    (hT : IsTerminal T) (p : x.torsor.sheaf.obj.obj (op T)) (q : y.torsor.sheaf.obj.obj (op T))
    (h : x.toB T p = y.toB T q) : Nonempty (x ≅ y) := by
  let sec : ∀ (P : Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj A)) (p : P.sheaf.obj.obj (op T)),
      P.sheaf.obj.sections := fun P p =>
    ⟨fun U => P.sheaf.obj.map (hT.from U.unop).op p, fun {U U'} f => by
      rw [← comp_apply, ← P.sheaf.obj.map_comp]
      exact congrArg (fun k => P.sheaf.obj.map k p) (Quiver.Hom.unop_inj (hT.hom_ext _ _))⟩
  let i := (Sheaf.Torsor.trivialHomEquiv x.torsor).symm (sec _ p)
  let j := (Sheaf.Torsor.trivialHomEquiv y.torsor).symm (sec _ q)
  have key : ∀ (z : QuotientObject K A B d) (p : z.torsor.sheaf.obj.obj (op T)) (W : C)
      (a : A.obj.obj (op W)), z.toB W (((Sheaf.Torsor.trivialHomEquiv z.torsor).symm
        (sec _ p)).hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv A (op W) (Multiplicative.ofAdd a))) =
        d.hom.app (op W) a + B.obj.map (hT.from W).op (z.toB T p) := fun z p W a => by
    rw [Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app, z.equivariant, z.toB_natural]
  refine ⟨asIso (X := x) (Y := y) { toIso := (asIso i).symm ≪≫ asIso j, compatible := fun W r => ?_ }⟩
  obtain ⟨g, rfl⟩ : ∃ g, i.hom.hom.app (op W) g = r :=
    ⟨(inv i).hom.hom.app (op W) r,
      congrArg (fun k : x.torsor ⟶ x.torsor => k.hom.hom.app (op W) r) (IsIso.inv_hom_id i)⟩
  obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A (op W)).surjective g
  have h1 : (inv i).hom.hom.app (op W) (i.hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv A (op W) a)) = abelianSheafToGrpSheafObjEquiv A (op W) a :=
    congrArg (fun k : Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf K).obj A) ⟶ _ =>
      k.hom.hom.app (op W) (abelianSheafToGrpSheafObjEquiv A (op W) a)) (IsIso.hom_inv_id i)
  refine (congrArg (fun t => y.toB W (j.hom.hom.app (op W) t)) h1).trans ?_
  exact (key y q W a.toAdd).trans ((congrArg (fun b => d.hom.app (op W) a.toAdd +
    B.obj.map (hT.from W).op b) h.symm).trans (key x p W a.toAdd).symm)

/-- Every point of `V` is the image of a section of a torsor. -/
theorem exists_quotientStackObj_section [Smooth G.hom] {T : Over S} (b : T ⟶ V) :
    ∃ (x : QuotientStackObj G V T) (s : T ⟶ x.E), s ≫ x.π = 𝟙 T ∧ s ≫ x.eps = b := by
  obtain ⟨h1, h2, h3, h4⟩ := trivialTorsor_isFppfGTorsor G V
  let x₀ : QuotientStackObj G V V :=
    { E := G ⊗ V, π := snd G V, act := TauCeti.freeModObj G V, isTorsor := h1, eps := γ[G, V]
      isEquivariant := h2 }
  refine ⟨QuotientStack.pullbackObj b x₀,
    pullback.lift (b ≫ lift (toUnit V ≫ η[G]) (𝟙 V)) (𝟙 T) ?_, pullback.lift_snd _ _ _, ?_⟩
  · rw [Category.assoc, Category.id_comp]
    exact (congrArg (b ≫ ·) h3).trans (Category.comp_id b)
  · refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
    rw [Category.assoc]
    exact (congrArg (b ≫ ·) h4).trans (Category.comp_id b)

/-- Every object of the quotient of abelian sheaves locally consists of points of a geometric
torsor. -/
theorem pointsFunctor_locally_essSurj [Smooth G.hom] (U : X) (y : sliceQuotientObjects J A B d U) :
    ∃ R ∈ J U, ∀ ⦃U' : X⦄ (f : U' ⟶ U), R f → ∃ x : QuotientStackObj G V (H.obj U'),
      Nonempty ((pointsFunctor hJ M U').obj x ≅ (QuotientObject.pullbackFunctor J A B d f).obj y) := by
  refine ⟨_, (GrothendieckTopology.mem_over_iff _ _).1 (y.torsor.coversTop (Over.mk (𝟙 U))),
    fun U' f hf => ?_⟩
  rw [Sieve.overEquiv_iff] at hf
  obtain ⟨⟨W, ⟨p⟩⟩, ⟨k⟩⟩ := hf
  let e : (Over.map f).obj (Over.mk (𝟙 U')) ⟶ W :=
    Over.homMk (U := (Over.map f).obj (Over.mk (𝟙 U'))) (V := Over.mk (f ≫ (Over.mk (𝟙 U)).hom))
      (𝟙 U') (by simp) ≫ k
  let q : ((QuotientObject.pullbackFunctor J A B d f).obj y).torsor.sheaf.obj.obj
    (op (Over.mk (𝟙 U'))) := y.torsor.sheaf.obj.map e.op p
  obtain ⟨x, s, hs, hb⟩ := exists_quotientStackObj_section (G := G) (V := V) (T := H.obj U')
    (M.pt U' (((QuotientObject.pullbackFunctor J A B d f).obj y).toB _ q))
  refine ⟨x, quotientObject_nonempty_iso Over.mkIdTerminal
    (Over.homMk s (hs.trans (H.map_id U').symm) : (Over.post H).obj (Over.mk (𝟙 U')) ⟶ Over.mk x.π)
    q ?_⟩
  exact ((M.pt U').symm_apply_eq).2 hb

end Pullback

section Comparison

variable {S : Scheme.{u}} {X : Type (u + 1)} [Category.{u} X] {J : GrothendieckTopology X}
  {H : X ⥤ Over S} [H.IsEquivalence]
  (hJ : H.inducedTopology (GrothendieckTopology.over Scheme.fppfTopology S) = J)
  {A B : Sheaf J AddCommGrpCat.{u}} {d : A ⟶ B} {G V : Over S} [GrpObj G] [ModObj G V]
  (M : TranslationModel H d G V)

theorem pointsPullbackIso_id (U : X) (x : QuotientStackObj G V (H.obj U)) :
    (pointsPullbackIso hJ M (𝟙 U)).hom.app x ≫
        (QuotientObject.pullbackIdIso J A B d U).hom.app ((pointsFunctor hJ M U).obj x) =
      (pointsFunctor hJ M U).map
        (((geometricQuotient H G V).mapId ⟨op U⟩).hom.toNatTrans.app x) := by
  refine quotientIso_ext_app _ _ fun W s => Over.OverMorphism.ext ?_
  refine Eq.trans ?_ (congrArg
    (pointLeft (π := (QuotientStack.pullbackObj (H.map (𝟙 U)) x).π) s ≫ ·)
      (geometricQuotient_mapId_u U x)).symm
  change H.map (𝟙 W.left) ≫ (pointLeft (π := (QuotientStack.pullbackObj (H.map (𝟙 U)) x).π) s ≫
    pullback.fst x.π (H.map (𝟙 U))) = _
  exact (congrArg (· ≫ _) (H.map_id W.left)).trans (Category.id_comp _)

theorem pointsPullbackIso_comp {U U' U'' : X} (f : U' ⟶ U) (g : U'' ⟶ U')
    (x : QuotientStackObj G V (H.obj U)) :
    (pointsPullbackIso hJ M (g ≫ f)).hom.app x ≫
        (QuotientObject.pullbackCompIso J A B d g f).hom.app ((pointsFunctor hJ M U).obj x) =
      (pointsFunctor hJ M U'').map
        (((geometricQuotient H G V).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) ≫
        (pointsPullbackIso hJ M g).hom.app (QuotientStack.pullbackObj (H.map f) x) ≫
          (QuotientObject.pullbackFunctor J A B d g).map ((pointsPullbackIso hJ M f).hom.app x) := by
  refine quotientIso_ext_app _ _ fun W s => Over.OverMorphism.ext ?_
  change H.map (𝟙 W.left) ≫ (pointLeft (π := (QuotientStack.pullbackObj (H.map (g ≫ f)) x).π) s ≫
      pullback.fst x.π (H.map (g ≫ f))) =
    ((pointLeft (π := (QuotientStack.pullbackObj (H.map (g ≫ f)) x).π) s ≫
      homU (x := QuotientStack.pullbackObj (H.map (g ≫ f)) x)
        (y := QuotientStack.pullbackObj (H.map g) (QuotientStack.pullbackObj (H.map f) x))
        (((geometricQuotient H G V).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x)) ≫
      pullback.fst (QuotientStack.pullbackObj (H.map f) x).π (H.map g)) ≫
        pullback.fst x.π (H.map f)
  refine ((congrArg (· ≫ _) (H.map_id W.left)).trans (Category.id_comp _)).trans ?_
  refine (congrArg (pointLeft (π := (QuotientStack.pullbackObj (H.map (g ≫ f)) x).π) s ≫ ·)
    (geometricQuotient_mapComp_u f g x).symm).trans ?_
  exact (congrArg (pointLeft (π := (QuotientStack.pullbackObj (H.map (g ≫ f)) x).π) s ≫ ·)
    (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm)

/-- The isomorphism of sheaves underlying a morphism of the quotient of abelian sheaves. -/
def quotientPresheafIso {C : Type u₁} [Category.{v₁} C] {K : GrothendieckTopology C}
    {A B : Sheaf K AddCommGrpCat.{w}} {d : A ⟶ B} {x y : QuotientObject K A B d} (f : x ⟶ y) :
    x.torsor.sheaf.obj ≅ y.torsor.sheaf.obj :=
  (sheafToPresheaf K (Type w)).mapIso (QuotientIso.carrierIso f)

theorem quotientPresheafIso_inv_hom {C : Type u₁} [Category.{v₁} C] {K : GrothendieckTopology C}
    {A B : Sheaf K AddCommGrpCat.{w}} {d : A ⟶ B} {x y : QuotientObject K A B d} (f : x ⟶ y)
    (W : C) (p : x.torsor.sheaf.obj.obj (op W)) :
    (quotientPresheafIso f).inv.app (op W) ((quotientPresheafIso f).hom.app (op W) p) = p := by
  simp

theorem pointsTranslate_aux {U : X} {q : QuotientStackObj G V (H.obj U)}
    {x : sliceQuotientObjects J A B d U} (r : pointsObj hJ M q ⟶ x) (W : Over U)
    (a : A.obj.obj (op W.left)) (s : (Over.post H).obj W ⟶ Over.mk q.π) :
    ((quotientPresheafIso r).inv.app (op W) (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
      (Multiplicative.ofAdd a) • (quotientPresheafIso r).hom.app (op W) s) :
        (Over.post H).obj W ⟶ Over.mk q.π).left =
      lift (M.grp W.left a) (pointLeft s) ≫ q.act.smul := by
  have h1 := (QuotientIso.toIso r).hom.map_smul (op W)
    (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a)) s
  have h2 := congrArg ((quotientPresheafIso r).inv.app (op W)) h1.symm
  exact congrArg (fun t : (Over.post H).obj W ⟶ Over.mk q.π => t.left)
    ((h2.trans (quotientPresheafIso_inv_hom _ _ _)).trans (pointsObj_smul hJ M q W a s))

include hJ in
/-- **Geometric torsors and sheaf torsors.** The stack of sheaf torsors with small morphism sets
is equivalent to the geometric quotient stack, and the sheaf of points of the geometric torsor
attached to an object is the given sheaf torsor, compatibly with the actions, the maps to `V`,
morphisms and restriction. -/
@[blueprint "geometric_torsor_comparison"]
public theorem exists_geometric_torsor_comparison
    [Smooth G.hom] [IsAffineHom G.hom]
    [∀ U, LocallySmall.{u} ((abelianQuotientStack J A B d).obj U)]
    (hP : (Pseudofunctor.shrinkHoms.{u} (abelianQuotientStack J A B d)).IsPrestack J) :
    ∃ (β : Pseudofunctor.shrinkHoms.{u} (abelianQuotientStack J A B d) ⟶
        H.op.toPseudofunctor.comp (quotientSlice G V))
      (ρ : ∀ (U : X) (z : (Pseudofunctor.shrinkHoms.{u} (abelianQuotientStack J A B d)).obj ⟨op U⟩),
        let x : sliceQuotientObjects J A B d U :=
          (ShrinkHoms.inverse ((abelianQuotientStack J A B d).obj ⟨op U⟩)).obj z
        let q : QuotientStackObj G V (H.obj U) := (β.app ⟨op U⟩).toFunctor.obj z
        (Over.post H).op ⋙ yoneda.obj (Over.mk q.π) ≅ x.torsor.sheaf.obj),
      (∀ U : X, (β.app ⟨op U⟩).toFunctor.IsEquivalence) ∧
      (∀ (U : X) (z : (Pseudofunctor.shrinkHoms.{u} (abelianQuotientStack J A B d)).obj ⟨op U⟩)
          (W : Over U) (a : A.obj.obj (op W.left)),
        let x : sliceQuotientObjects J A B d U :=
          (ShrinkHoms.inverse ((abelianQuotientStack J A B d).obj ⟨op U⟩)).obj z
        let q : QuotientStackObj G V (H.obj U) := (β.app ⟨op U⟩).toFunctor.obj z
        ∀ s : (Over.post H).obj W ⟶ Over.mk q.π,
          ((ρ U z).inv.app (op W) (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a) • (ρ U z).hom.app (op W) s)).left =
            lift (M.grp W.left a) (show H.obj W.left ⟶ q.E from s.left) ≫ q.act.smul ∧
          M.pt W.left (x.toB W ((ρ U z).hom.app (op W) s)) = s.left ≫ q.eps) ∧
      (∀ (U : X) {z z' : (Pseudofunctor.shrinkHoms.{u} (abelianQuotientStack J A B d)).obj ⟨op U⟩}
          (f : z ⟶ z') (W : Over U),
        let q : QuotientStackObj G V (H.obj U) := (β.app ⟨op U⟩).toFunctor.obj z
        let fP : (ShrinkHoms.inverse ((abelianQuotientStack J A B d).obj ⟨op U⟩)).obj z ⟶
            (ShrinkHoms.inverse ((abelianQuotientStack J A B d).obj ⟨op U⟩)).obj z' :=
          (ShrinkHoms.inverse ((abelianQuotientStack J A B d).obj ⟨op U⟩)).map f
        let fG : q ⟶ (β.app ⟨op U⟩).toFunctor.obj z' := (β.app ⟨op U⟩).toFunctor.map f
        ∀ s : (Over.post H).obj W ⟶ Over.mk q.π,
          ((ρ U z').inv.app (op W) ((QuotientIso.toIso fP).hom.hom.hom.app (op W)
            ((ρ U z).hom.app (op W) s))).left = s.left ≫ QuotientStackHom.u fG) ∧
      (∀ {U U' : X} (h : U' ⟶ U)
          (z : (Pseudofunctor.shrinkHoms.{u} (abelianQuotientStack J A B d)).obj ⟨op U⟩)
          (W : Over U'),
        let z' := ((Pseudofunctor.shrinkHoms.{u} (abelianQuotientStack J A B d)).map
          h.op.toLoc).toFunctor.obj z
        let q : QuotientStackObj G V (H.obj U) := (β.app ⟨op U⟩).toFunctor.obj z
        let q' : QuotientStackObj G V (H.obj U') := (β.app ⟨op U'⟩).toFunctor.obj z'
        let comp : q' ⟶ QuotientStack.pullbackObj (H.map h) q :=
          (β.naturality h.op.toLoc).hom.toNatTrans.app z
        ∀ s : (Over.post H).obj W ⟶ Over.mk q'.π,
          ∃ v : (Over.post H).obj ((Over.map h).obj W) ⟶ Over.mk q.π,
            v.left = s.left ≫ QuotientStackHom.u comp ≫ pullback.fst q.π (H.map h) ∧
            (ρ U' z').hom.app (op W) s = (ρ U z).hom.app (op ((Over.map h).obj W)) v) := by
  have hstack : (quotientSlice G V).IsStack (GrothendieckTopology.over Scheme.fppfTopology S) :=
    quotientSlice_isStack G V
  have hK : (geometricQuotient H G V).IsStack J :=
    isStack_of_siteEquivalence H.asEquivalence hJ (quotientSlice G V)
  obtain ⟨β, ρ, hβ, hρ⟩ := exists_strongTrans_inverse_of_locally_essSurj (J := J)
    (K := geometricQuotient H G V) (abelianQuotientStack J A B d) hK hP
    (fun U => pointsFunctor hJ M U.as.unop)
    (fun f => pointsPullbackIso hJ M f.as.unop)
    (fun U x => pointsPullbackIso_id hJ M U.as.unop x)
    (fun f g x => pointsPullbackIso_comp hJ M f.as.unop g.as.unop x)
    (fun U => pointsFunctor_full hJ M U.as.unop)
    (fun U => pointsFunctor_faithful hJ M U.as.unop)
    (fun U y => pointsFunctor_locally_essSurj hJ M U y)
  refine ⟨β, fun U z => quotientPresheafIso ((ρ ⟨op U⟩).hom.app z), fun U => hβ ⟨op U⟩,
    ?_, ?_, ?_⟩
  · intro U z W a x q s
    refine ⟨?_, ?_⟩
    · exact pointsTranslate_aux hJ M ((ρ ⟨op U⟩).hom.app z) W a s
    · have h1 := ((ρ ⟨op U⟩).hom.app z).compatible W s
      exact (congrArg (M.pt W.left) h1).trans ((M.pt W.left).apply_symm_apply _)
  · intro U z z' f W q fP fG s
    have h1 := congrArg (fun k : pointsObj hJ M q ⟶ _ =>
      (QuotientIso.toIso k).hom.hom.hom.app (op W) s) ((ρ ⟨op U⟩).hom.naturality f)
    have h2 := congrArg ((quotientPresheafIso ((ρ ⟨op U⟩).hom.app z')).inv.app (op W)) h1.symm
    exact congrArg (fun t : (Over.post H).obj W ⟶ Over.mk
      (QuotientStackObj.π (T := H.obj U) ((β.app ⟨op U⟩).toFunctor.obj z')) => t.left)
      (h2.trans (quotientPresheafIso_inv_hom _ _ _))
  · intro U U' h z W z' q q' comp s
    refine ⟨pointsFst h q W (s ≫ Over.homMk (homU comp) (QuotientStackHom.overT comp)),
      Category.assoc _ _ _, ?_⟩
    exact (congrArg (fun k : pointsObj hJ M q' ⟶ _ =>
      (QuotientIso.toIso k).hom.hom.hom.app (op W) s) (hρ h.op.toLoc z)).symm

end Comparison

end HodgeAtoms.Stack
