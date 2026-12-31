module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_families
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_families
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Components of the naturality isomorphism of `markedCurveFamiliesReindex`: the
`NatIso.ofComponents` form of `markedCurveFamiliesReindexNatIso`, for cross-file rewriting. -/
lemma markedCurveFamiliesReindexNatIso_hom_app (n : ℕ) (σ : Equiv.Perm (Fin n))
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
    (X : (markedCurveFamilies.{u} n).obj a) :
    (markedCurveFamiliesReindexNatIso n σ f).hom.app X =
      (eqToIso (reindexFibrePullObjEq n σ f X)).hom := by
  show (NatIso.ofComponents (fun X => eqToIso (reindexFibrePullObjEq n σ f X))
      (markedCurveFamiliesReindex_naturality n σ f)).hom.app X = _
  exact NatIso.ofComponents_hom_app _ _ _

/-- On an object, the identity coherence isomorphism of `markedCurveFamilies` acts on the
underlying total space by the first projection `C ×_T T ⟶ C`. -/
lemma markedCurveFamilies_mapId_hom_app_left_hom (n : ℕ)
    (a : LocallyDiscrete Scheme.{u}ᵒᵖ) (X : (markedCurveFamilies.{u} n).obj a) :
    (((markedCurveFamilies.{u} n).mapId a).hom.toNatTrans.app X).hom.iso.hom.1.left.hom =
      pullback.fst X.obj.of.space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map (𝟙 a.as.unop))) := by
  have keyCore : ∀ (Z : Core (MarkedCurveFamily a.as.unop n)),
      (((markedCurveFamiliesAnyGenus.{u} n).mapId a).hom.toNatTrans.app Z).iso.hom.1.left.hom =
        pullback.fst Z.of.space.hom.hom
          (InducedCategory.Hom.hom (AlgSpace.ofScheme.map (𝟙 a.as.unop))) := by
    intro Z
    have hF : ∀ Z : Core (MarkedCurveFamily a.as.unop n),
        ((markedCurveFamiliesAnyGenus.{u} n).mapId a).hom.toNatTrans.app Z =
          (Core.isoMk ((MarkedCurveFamily.pullbackIdIso a.as.unop n).app Z.of)).hom :=
      fun _ => rfl
    rw [hF, Core.isoMk_hom_iso]
    dsimp only [MarkedCurveFamily.pullbackIdIso]
    rw [Iso.app_hom]
    simp only [NatIso.ofComponents_hom_app]
    dsimp only [MarkedCurveFamily.homMk, Over.homMk_left]
  exact keyCore X.obj

/-- Pulling back the total space of a reindexed family along the identity base map gives the
same first projection as before reindexing. -/
lemma markedCurveFamilies_reindex_pullback_fst_heq (n : ℕ) (σ : Equiv.Perm (Fin n))
    (a : LocallyDiscrete Scheme.{u}ᵒᵖ) (X : (markedCurveFamilies.{u} n).obj a) :
    HEq
      (pullback.fst
        (((MarkedCurveSections.reindexFibreFunctor σ a.as.unop).obj X).obj.of.space.hom.hom)
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map (𝟙 a.as.unop))))
      (pullback.fst X.obj.of.space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map (𝟙 a.as.unop)))) := by
  rfl

/-- On an object, the composition coherence isomorphism of `markedCurveFamilies` acts on total
spaces by the total-space morphism of the canonical pullback-composition isomorphism. -/
lemma markedCurveFamilies_mapComp_hom_app_left_hom (n : ℕ)
    {a b c : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (X : (markedCurveFamilies.{u} n).obj a) :
    (((markedCurveFamilies.{u} n).mapComp f g).hom.toNatTrans.app X).hom.iso.hom.1.left.hom =
      ((MarkedCurveFamily.pullbackCompIso f.as.unop g.as.unop n).app X.obj.of).hom.1.left.hom := by
  have keyCore : ∀ (Z : Core (MarkedCurveFamily a.as.unop n)),
      (((markedCurveFamiliesAnyGenus.{u} n).mapComp f g).hom.toNatTrans.app Z).iso.hom.1.left.hom =
        ((MarkedCurveFamily.pullbackCompIso f.as.unop g.as.unop n).app Z.of).hom.1.left.hom := by
    intro Z
    have hF : ∀ Z : Core (MarkedCurveFamily a.as.unop n),
        ((markedCurveFamiliesAnyGenus.{u} n).mapComp f g).hom.toNatTrans.app Z =
          (Core.isoMk ((MarkedCurveFamily.pullbackCompIso f.as.unop g.as.unop n).app Z.of)).hom :=
      fun _ => rfl
    rw [hF, Core.isoMk_hom_iso]
  exact keyCore X.obj

/-- Under the exposed library definitions, the two sides of the coherence of the naturality
isomorphism at a composite of arrows are definitionally equal after expanding the component
morphisms. -/
lemma markedCurveFamiliesReindex_naturality_comp_app_aux (n : ℕ) (σ : Equiv.Perm (Fin n))
    {a b c : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (X : (markedCurveFamilies.{u} n).obj a) :
    ((((Cat.Hom.isoMk (markedCurveFamiliesReindexNatIso n σ (f ≫ g))).hom ≫
        Bicategory.whiskerLeft (MarkedCurveSections.reindexFibreFunctor σ a.as.unop).toCatHom
          ((markedCurveFamilies.{u} n).mapComp f g).hom).toNatTrans).app X).hom.iso.hom.1.left.hom =
      (((Bicategory.whiskerRight ((markedCurveFamilies.{u} n).mapComp f g).hom
          (MarkedCurveSections.reindexFibreFunctor σ c.as.unop).toCatHom ≫
        (α_ _ _ _).hom ≫
        Bicategory.whiskerLeft ((markedCurveFamilies.{u} n).map f)
          (Cat.Hom.isoMk (markedCurveFamiliesReindexNatIso n σ g)).hom ≫
        (α_ _ _ _).inv ≫
        Bicategory.whiskerRight
          (Cat.Hom.isoMk (markedCurveFamiliesReindexNatIso n σ f)).hom
          ((markedCurveFamilies.{u} n).map g) ≫
        (α_ _ _ _).hom).toNatTrans).app X).hom.iso.hom.1.left.hom := by
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app, Cat.Hom.isoMk_hom,
    NatTrans.toCatHom₂_toNatTrans, markedCurveFamiliesReindexNatIso_hom_app,
    Functor.toCatHom_toFunctor, eqToIso.hom, eqToHom_refl, eqToHom_map,
    Category.id_comp]
  repeat rw [markedCurveFamilies_comp_left_hom]
  repeat rw [markedCurveFamilies_eqToHom_left_hom]
  repeat rw [markedCurveFamilies_mapComp_hom_app_left_hom]
  repeat rw [MarkedCurveSections.reindexFibreFunctor_map_left_hom]
  repeat rw [markedCurveFamilies_id_left_hom]
  repeat rw [markedCurveFamilies_mapComp_hom_app_left_hom]
  apply eq_of_heq
  rfl

end HodgeAtoms.Stack
