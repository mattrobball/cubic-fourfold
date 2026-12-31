module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.strictify_represented_diagram_map
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_diagram
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_double_cover_models
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.semi_simplex_double
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api

/-! # The doubling map on relative Čech diagrams

The relative Čech diagram of `U ×_G U → G` maps to the relative Čech diagram of
`U → G` precomposed with the doubling functor, by listing the two factors of
every lift. Every level of this map is an isomorphism. -/

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Opposite Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "DoubleCover" a:max =>
  (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a a ≫ a)

set_option hygiene false in
set_option quotPrecheck false in
local notation "PairSrc" a:max k:max =>
  (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k) (𝟙 _) (DoubleCover a))

set_option hygiene false in
set_option quotPrecheck false in
local notation "PairMid" a:max k:max =>
  (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k × Bool) (𝟙 _) a)

section Level
variable {U G : SchPseudofunctor.{u}} (α : U ⟶ G)

/-- If the Čech level of the doubled degree has an algebraic-space model, then the
level indexed by the pairs of a vertex and a tag has at most one map between two
points. -/
theorem relativeCechPairMid_thin {X : SemiSimplexCategory} {A : SchemePresheaf.{u}}
    (E : Bicategory.Equivalence
      (relativeCechLevel.{u + 1, u, u, u + 1}
        (Fin ((semiSimplexDoubleFunctor.obj X).len + 1)) (𝟙 G) α)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} A))
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (PairMid α (X.len + 1)).obj b} (p q : x ⟶ y) :
    p = q := by
  have := E.isEquivalence_hom_app b
  have : ((E.hom.app b).toFunctor).Faithful := Functor.IsEquivalence.faithful
  let R := ((relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexDoubleIdx X).symm
    (𝟙 G) α).app b).toFunctor
  have h : R.map p = R.map q := by
    rcases b with ⟨⟨T⟩⟩
    exact (E.hom.app _).toFunctor.map_injective (Subsingleton.elim _ _)
  apply CategoricalPullback.hom_ext
  · have h1 := congrArg CategoricalPullback.Hom.fst h
    exact h1
  · funext s
    obtain ⟨j, rfl⟩ := (semiSimplexDoubleIdx X).symm.surjective s
    have h2 := congrFun (congrArg CategoricalPullback.Hom.snd h) j
    exact h2

private def relativeCechPairComponent (X : SemiSimplexCategory)
    (hThin : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (PairMid α (X.len + 1)).obj b}
      (p q : x ⟶ y), p = q) :
    PairSrc α (X.len + 1) ⟶ relativeCechLevel.{u + 1, u, u, u + 1}
      (Fin ((semiSimplexDoubleFunctor.obj X).len + 1)) (𝟙 G) α :=
  relativeCechPairLevelMap α (X.len + 1) hThin ≫
    relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexDoubleIdx X).symm (𝟙 G) α

private def relativeCechPairComponentSquare {X Y : SemiSimplexCategory} (f : X ⟶ Y)
    (hX : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (PairMid α (X.len + 1)).obj b}
      (p q : x ⟶ y), p = q)
    (hY : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : (PairMid α (Y.len + 1)).obj b}
      (p q : x ⟶ y), p = q) :
    relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexVertexMap f) (𝟙 G) _ ≫
        relativeCechPairComponent α X hX ≅
      relativeCechPairComponent α Y hY ≫ relativeCechReindex.{u + 1, u, u, u + 1}
        (semiSimplexVertexMap (semiSimplexDoubleFunctor.map f)) (𝟙 G) α :=
  (Bicategory.associator _ _ _).symm ≪≫
    whiskerRightIso (relativeCechPairLevelMapReindex α (semiSimplexVertexMap f) hY hX) _ ≪≫
    Bicategory.associator _ _ _ ≪≫
    whiskerLeftIso _ ((relativeCechReindexComp.{u + 1, u, u, u + 1} _ _ (𝟙 G) α).symm ≪≫
      eqToIso (congrArg (fun r => relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 G) α)
        (semiSimplexDoubleIdx_symm_map f)) ≪≫
      relativeCechReindexComp.{u + 1, u, u, u + 1} _ _ (𝟙 G) α) ≪≫
    (Bicategory.associator _ _ _).symm

end Level

section J
variable {U G : SchPseudofunctor.{u}} (α : U ⟶ G)
variable {Am DAm : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u}}
  (eAm : ∀ n : SemiSimplexCategoryᵒᵖ, Bicategory.Equivalence
    ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 G)
      (DoubleCover α)).obj ⟨n⟩)
    (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (Spaces.AlgSpace.toPresheaf.obj (Am n))))
  (eDA : ∀ n : SemiSimplexCategoryᵒᵖ, Bicategory.Equivalence
    ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 G) α).obj ⟨n⟩)
    (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (Spaces.AlgSpace.toPresheaf.obj (DAm n))))

/-- The doubling map from the represented Čech diagram of `U ×_G U → G` to the
represented Čech diagram of `U → G` precomposed with the doubling functor. -/
def relativeCechPairDoubleMap :
    strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 G)
      (DoubleCover α)) Am eAm ⟶
    semiSimplexDoubleFunctor.op ⋙ strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 G) α) DAm eDA :=
  strictifyRepresentedDiagramMap
    (G := (semiSimplexDoubleFunctor.op.toPseudofunctor).comp
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 G) α))
    (fun n => relativeCechPairComponent α n.unop
      (relativeCechPairMid_thin α (eDA (semiSimplexDoubleFunctor.op.obj n))))
    (fun {_ _} f => relativeCechPairComponentSquare α f.unop _ _) eAm
    (fun n => eDA (semiSimplexDoubleFunctor.op.obj n))

/-- On points the doubling map lists the two factors of every lift. -/
theorem relativeCechPairDoubleMap_point (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ)
    (y : (Spaces.AlgSpace.toPresheaf.obj (Am n)).obj W) :
    Nonempty (((eDA (semiSimplexDoubleFunctor.op.obj n)).inv.app ⟨W⟩).toFunctor.obj
        ⟨⟨((relativeCechPairDoubleMap α eAm eDA).app n).hom.app W y⟩⟩ ≅
      ((relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexDoubleIdx n.unop).symm (𝟙 G)
          α).app ⟨W⟩).toFunctor.obj
        (((relativeCechPairLevelMap α (n.unop.len + 1)
          (relativeCechPairMid_thin α (eDA (semiSimplexDoubleFunctor.op.obj n)))).app
          ⟨W⟩).toFunctor.obj (((eAm n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨y⟩⟩))) :=
  ⟨((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
    (eDA (semiSimplexDoubleFunctor.op.obj n)).unit ⟨W⟩)).app _).symm⟩

private def relativeCechPairReindexEquiv {F H : SchPseudofunctor.{u}} {I J : Type} (e : I ≃ J)
    (f : F ⟶ G) (t : H ⟶ G) :
    Bicategory.Equivalence (relativeCechLevel.{u + 1, u, u, u + 1} I f t)
      (relativeCechLevel.{u + 1, u, u, u + 1} J f t) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := relativeCechReindex.{u + 1, u, u, u + 1} e.symm f t)
    (g := relativeCechReindex.{u + 1, u, u, u + 1} e f t)
    ((relativeCechReindexComp.{u + 1, u, u, u + 1} e.symm e f t).symm ≪≫
      eqToIso (congrArg (fun r => relativeCechReindex.{u + 1, u, u, u + 1} r f t)
        (funext fun j => e.symm_apply_apply j)) ≪≫
      relativeCechReindexId.{u + 1, u, u, u + 1} I f t).symm
    ((relativeCechReindexComp.{u + 1, u, u, u + 1} e e.symm f t).symm ≪≫
      eqToIso (congrArg (fun r => relativeCechReindex.{u + 1, u, u, u + 1} r f t)
        (funext fun j => e.apply_symm_apply j)) ≪≫
      relativeCechReindexId.{u + 1, u, u, u + 1} J f t)

private theorem relativeCechPair_isIso_of_model_equiv {A B : SchemePresheaf.{u}}
    {P Q : SchPseudofunctor.{u}}
    (e : Bicategory.Equivalence P (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} A))
    (d : Bicategory.Equivalence Q (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} B))
    (c : Bicategory.Equivalence P Q) (k : P ⟶ Q) (hk : c.hom = k) :
    IsIso (homOfStrongTrans (e.inv ≫ k ≫ d.hom)) := by
  subst hk
  let c' := c.trans d
  refine ⟨homOfStrongTrans (c'.inv ≫ e.hom), ?_, ?_⟩
  · rw [← homOfStrongTrans_functorial.2.1, ← homOfStrongTrans_functorial.1]
    exact homOfStrongTrans_functorial.2.2
      (Bicategory.associator _ _ _ ≪≫ whiskerLeftIso e.inv
        ((Bicategory.associator c'.hom c'.inv e.hom).symm ≪≫
          whiskerRightIso c'.unit.symm e.hom ≪≫ Bicategory.leftUnitor _) ≪≫ e.counit)
  · rw [← homOfStrongTrans_functorial.2.1, ← homOfStrongTrans_functorial.1]
    exact homOfStrongTrans_functorial.2.2
      (Bicategory.associator _ _ _ ≪≫ whiskerLeftIso c'.inv
        ((Bicategory.associator e.hom e.inv c'.hom).symm ≪≫
          whiskerRightIso e.unit.symm c'.hom ≪≫ Bicategory.leftUnitor _) ≪≫ c'.counit)

/-- Every level of the doubling map is an isomorphism. -/
theorem relativeCechPairDoubleMap_app_isIso (n : SemiSimplexCategoryᵒᵖ) :
    IsIso ((relativeCechPairDoubleMap α eAm eDA).app n) := by
  have hThin := relativeCechPairMid_thin α (eDA (semiSimplexDoubleFunctor.op.obj n))
  have hc : ((relativeCechPairLevelEquiv α (n.unop.len + 1) hThin).trans
      (relativeCechPairReindexEquiv (semiSimplexDoubleIdx n.unop) (𝟙 G) α)).hom =
      relativeCechPairComponent α n.unop hThin := by
    show (relativeCechPairLevelEquiv α (n.unop.len + 1) hThin).hom ≫
        (relativeCechPairReindexEquiv (semiSimplexDoubleIdx n.unop) (𝟙 G) α).hom = _
    rw [relativeCechPairLevelEquiv_hom]
    rfl
  have h := relativeCechPair_isIso_of_model_equiv (eAm n)
    (eDA (semiSimplexDoubleFunctor.op.obj n))
    ((relativeCechPairLevelEquiv α (n.unop.len + 1) hThin).trans
      (relativeCechPairReindexEquiv (semiSimplexDoubleIdx n.unop) (𝟙 G) α)) _ hc
  have : IsIso (Spaces.AlgSpace.toPresheaf.map
      ((relativeCechPairDoubleMap α eAm eDA).app n)) := h
  exact isIso_of_reflects_iso _ Spaces.AlgSpace.toPresheaf

/-- Points of a transition map of a strictified diagram. -/
private theorem relativeCechPair_strictify_map_point {n m : SemiSimplexCategoryᵒᵖ} (f : n ⟶ m)
    (W : Scheme.{u}ᵒᵖ) (y : (Spaces.AlgSpace.toPresheaf.obj (DAm n)).obj W) :
    Nonempty (((eDA m).inv.app ⟨W⟩).toFunctor.obj
        ⟨⟨((strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1}
          (C := Scheme.{u}) (𝟙 G) α) DAm eDA).map f).hom.app W y⟩⟩ ≅
      ((relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexVertexMap f.unop) (𝟙 G) α).app
        ⟨W⟩).toFunctor.obj (((eDA n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨y⟩⟩)) :=
  ⟨((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (eDA m).unit ⟨W⟩)).app _).symm⟩

/-- A map of represented Čech diagrams whose points are one side of the tagged
lifts is the doubling map followed by the matching vertex inclusion. -/
theorem relativeCechPairDoubleMap_proj_eq (s : Bool)
    (θ : 𝟭 SemiSimplexCategory ⟶ semiSimplexDoubleFunctor)
    (hθ : ∀ X, (semiSimplexDoubleIdx X).symm ∘ semiSimplexVertexMap (θ.app X) =
      fun i => (i, s))
    (sq : ∀ (k : ℕ) (W : LocallyDiscrete Scheme.{u}ᵒᵖ), (PairSrc α k).obj W →
        (relativeCechLevel.{u + 1, u, u, u + 1} (Fin k) (𝟙 G) α).obj W)
    (hsq : ∀ (k : ℕ) (hThin : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
          {x y : (PairMid α k).obj b} (p q : x ⟶ y), p = q)
        (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : (PairSrc α k).obj W),
      Nonempty (((relativeCechReindex.{u + 1, u, u, u + 1} (fun i : Fin k => (i, s)) (𝟙 G)
          α).app W).toFunctor.obj (((relativeCechPairLevelMap α k hThin).app W).toFunctor.obj y) ≅
        sq k W y))
    (π : strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 G) (DoubleCover α)) Am eAm ⟶
      strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 G) α) DAm eDA)
    (hπ : ∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ)
      (x : (Spaces.AlgSpace.toPresheaf.obj (Am n)).obj W),
      Nonempty (((eDA n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨(π.app n).hom.app W x⟩⟩ ≅
        sq (n.unop.len + 1) ⟨W⟩ (((eAm n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩)))
    (n : SemiSimplexCategoryᵒᵖ) :
    π.app n = (relativeCechPairDoubleMap α eAm eDA).app n ≫
      (strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 G) α) DAm eDA).map (θ.app n.unop).op := by
  apply ObjectProperty.hom_ext
  ext W x
  let y : (PairSrc α (n.unop.len + 1)).obj ⟨W⟩ :=
    ((eAm n).inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
  have hThin := relativeCechPairMid_thin α (eDA (semiSimplexDoubleFunctor.op.obj n))
  let R (r : Fin (n.unop.len + 1) → Fin (n.unop.len + 1) × Bool) :=
    ((relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 G) α).app ⟨W⟩).toFunctor.obj
      (((relativeCechPairLevelMap α (n.unop.len + 1) hThin).app ⟨W⟩).toFunctor.obj y)
  have h1 := (hπ n W x).some
  have h2 := (hsq (n.unop.len + 1) hThin ⟨W⟩ y).some
  have h3 : R (fun i => (i, s)) ≅
      R ((semiSimplexDoubleIdx n.unop).symm ∘ semiSimplexVertexMap (θ.app n.unop)) :=
    eqToIso (congrArg R (hθ n.unop).symm)
  have h4 := ((relativeCechReindex.{u + 1, u, u, u + 1} (semiSimplexVertexMap (θ.app n.unop))
    (𝟙 G) α).app ⟨W⟩).toFunctor.mapIso (relativeCechPairDoubleMap_point α eAm eDA n W x).some
  have h5 := (relativeCechPair_strictify_map_point α eDA (θ.app n.unop).op W
    (((relativeCechPairDoubleMap α eAm eDA).app n).hom.app W x)).some
  exact eq_of_isomorphic_model_points (eDA n) W _ _
    (h1 ≪≫ h2.symm ≪≫ h3 ≪≫ h4.symm ≪≫ h5.symm)

end J
end HodgeAtoms.Stack
