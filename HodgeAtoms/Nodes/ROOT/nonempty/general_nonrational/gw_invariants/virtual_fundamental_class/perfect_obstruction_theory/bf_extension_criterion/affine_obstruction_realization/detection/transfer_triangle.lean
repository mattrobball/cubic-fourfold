module

public meta import HodgeAtoms.Blueprint.Attr
import StacksFrontier.Homology.DerivedCategory.LocallySmall
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.tower_adjunct.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.tower_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.tower_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pullback_restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.direct_restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.inverse_transfer.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transfer_generator.api

public section
open CategoryTheory CategoryTheory.Sheaf Opposite Simplicial
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf
namespace HodgeAtoms.Stack
universe w

set_option quotPrecheck false in
local notation "P(" f ")" => cotangentSimplicialModuleOfSheafMap f
set_option quotPrecheck false in
local notation "X(" f "," n ")" =>
  ((AlgebraicTopology.alternatingFaceMapComplex _).obj (P(f))).extendXIso
    ComplexShape.embeddingDownNat (ComplexShape.embeddingDownNat_f n)

/-- Degreewise factorizations of a map into a nonpositive complex
give the comparison through the composite functor. -/
theorem affineObstruction_cochain_factor
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D] [Limits.HasZeroMorphisms E]
    {F : C ⥤ D} {G : D ⥤ E} {L : C ⥤ E}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [L.PreservesZeroMorphisms]
    (i : L ≅ F ⋙ G) (Z : CochainComplex C ℤ)
    {T T' : CochainComplex D ℤ} {Y Y' W : CochainComplex E ℤ}
    (d : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Z ⟶ T) [IsIso d]
    (c : T ≅ T') (v : Y ≅ Y')
    (l : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj T' ≅ W)
    (b : W ⟶ Y') (a : (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj Z ⟶ Y)
    (hy : ∀ m, 0 < m → Limits.IsZero (Y'.X m))
    (h : ∀ n : ℕ, let m := -(n : ℤ)
      ∃ (X : C) (U : D) (V : E) (x : Z.X m ⟶ X) (u : F.obj X ⟶ U)
        (k : L.obj X ⟶ V) (y : U ⟶ T.X m) (z : V ⟶ Y.X m),
        d.f m = F.map x ≫ u ≫ y ∧ a.f m = L.map x ≫ k ≫ z ∧
        k ≫ z ≫ v.hom.f m = i.hom.app X ≫ G.map (u ≫ y ≫ c.hom.f m) ≫ l.hom.f m ≫ b.f m) :
    ∃ j : (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj Z ≅ W,
      a ≫ v.hom = j.hom ≫ b := by
  let j := ((CategoryTheory.Functor.mapHomologicalComplexCompIso i.symm
      (ComplexShape.up ℤ)).app Z).symm ≪≫
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso (asIso d ≪≫ c) ≪≫ l
  refine ⟨j, HomologicalComplex.hom_ext _ _ fun m => ?_⟩
  by_cases hm : 0 < m
  · exact (hy m hm).eq_of_tgt _ _
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
  let m := -(n : ℤ)
  obtain ⟨X, U, V, x, u, k, y, z, hd, ha, hb⟩ := h n
  change a.f m ≫ v.hom.f m =
    (i.hom.app (Z.X m) ≫ G.map (d.f m ≫ c.hom.f m) ≫ l.hom.f m) ≫ b.f m
  rw [ha, Category.assoc, Category.assoc, hb, ← Category.assoc, i.hom.naturality, hd]
  change (i.hom.app (Z.X m) ≫ G.map (F.map x)) ≫ G.map (u ≫ y ≫ c.hom.f m) ≫ l.hom.f m ≫ b.f m = _
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Identify the transfer on simplicial terms before passing to complexes. -/
theorem affineObstruction_transfer_terms
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' T : Sheaf K CommRingCat.{w}}
    (s : A ⟶ B) (g : RingedToposMorphism B T)
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (t : A' ⟶ (ringedInverseImage g.geometric).obj B)
    (h : (ringedInverseImage g.geometric).map s ≫ 𝟙 _ = a ≫ t) :
    let B' := (ringedInverseImage g.geometric).obj B
    let f : RingedToposMorphism B B' := ⟨g.geometric, 𝟙 B'⟩
    let r := t ≫ g.structureMap
    let hr : (ringedInverseImage g.geometric).map s ≫ g.structureMap = a ≫ r := by
      rw [Category.comp_id] at h
      rw [h, Category.assoc]
    let G := towerExtendScalars.{w,w,w} K g.structureMap
    ∃ (i : modulePullback B T g ≅ modulePullback B B' f ⋙ G)
      (c : cotangentCochainComplexOfSheafMap.{w} t ≅ cotangentComplex.{w,w,w} K t)
      (v : cotangentCochainComplexOfSheafMap.{w} r ≅ cotangentComplex.{w,w,w} K r),
      ∀ n : ℕ,
      let m := -(n : ℤ)
      let sq := (squareCotangentComplexMap (towerBaseChangeSquare.{w,w,w} K t g.structureMap)).f m
      let k := (ringedToposCotangentSimplicialMap_exists.{w} s r g a hr).choose.app (op ⦋n⦌)
      let u := (ringedToposCotangentSimplicialMap_exists.{w} s t f a h).choose.app (op ⦋n⦌)
      let p := (X(r,n)).inv ≫ v.hom.f m
      let q := (X(t,n)).inv ≫ c.hom.f m
      ((modulePullbackDirectImageAdjunction B T g).homEquiv _ _).symm k ≫ p =
        i.hom.app ((cotangentSimplicialModuleOfSheafMap.{w} s).obj (op ⦋n⦌)) ≫
          G.map (((modulePullbackDirectImageAdjunction B B' f).homEquiv _ _).symm u ≫ q) ≫
          ((towerExtendRestrictAdjunction.{w,w,w} K g.structureMap).homEquiv _ _).symm sq := by
  intro B' f r hr G
  let af := modulePullbackDirectImageAdjunction B B' f
  let ag := modulePullbackDirectImageAdjunction B T g
  let ab := towerExtendRestrictAdjunction.{w,w,w} K g.structureMap
  obtain ⟨e, he⟩ := affineObstruction_direct_restrict g
  obtain ⟨i, hi⟩ := affineObstruction_pullback_restrict af ab ag e
  obtain ⟨c, v, hcv⟩ := affineObstruction_tower_generator.{w} t g.structureMap
  refine ⟨i, c, v, ?_⟩
  intro n m sq k u p q
  refine hi (X := (cotangentSimplicialModuleOfSheafMap.{w} s).obj (op ⦋n⦌)) (Y := (cotangentSimplicialModuleOfSheafMap.{w} t).obj (op ⦋n⦌))
    (Z := (cotangentComplex.{w,w,w} K t).X m) (V := (cotangentSimplicialModuleOfSheafMap.{w} r).obj (op ⦋n⦌))
    (W := (cotangentComplex.{w,w,w} K r).X m) k u sq p q ?_
  dsimp only [k, u, f, B', hr, r]
  refine @affineObstruction_tower_adjunct.{w} C D _ _ J K _ _ _ _ _ _ A B A' T s g a t h n
    ((cotangentComplex.{w,w,w} K r).X m) e (he _) p (q ≫ sq) ?_
  have eq : q ≫ sq = (X(t,n)).inv ≫ c.hom.f m ≫ sq := Category.assoc _ _ _
  rw [eq]
  exact hcv n

set_option backward.isDefEq.respectTransparency false in
/-- Cotangent transfer over an isomorphism on the base rings presents
the first arrow of the tower on the target site. -/
theorem affineObstruction_transfer_triangle
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' T : Sheaf K CommRingCat.{w}}
    (s : A ⟶ B) (g : RingedToposMorphism B T)
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (t : A' ⟶ (ringedInverseImage g.geometric).obj B)
    (h : (ringedInverseImage g.geometric).map s ≫ 𝟙 _ = a ≫ t)
    [IsIso a]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))] :
    let _ : (modulePullback B T g).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso B T g).choose
    let r := t ≫ g.structureMap
    let hr : (ringedInverseImage g.geometric).map s ≫ g.structureMap = a ≫ r := by
      rw [Category.comp_id] at h
      rw [h, Category.assoc]
    ∃ (j : ((modulePullback B T g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (cotangentCochainComplexOfSheafMap.{w} s) ≅ baseChangedCotangentComplex.{w,w,w} K t g.structureMap)
      (v : cotangentCochainComplexOfSheafMap.{w} r ≅ cotangentComplex.{w,w,w} K r),
      cotangentTransferComplexMap.{w} s r g a hr ≫ v.hom =
        j.hom ≫ towerCotangentBaseChange.{w,w,w} K t g.structureMap := by
  intro addG r hr
  let B' := (ringedInverseImage g.geometric).obj B
  let f : RingedToposMorphism B B' := ⟨g.geometric, 𝟙 B'⟩
  let : IsIso f.structureMap := inferInstanceAs (IsIso (𝟙 B'))
  let : HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B')) :=
    Stacks.SheafOfModules.hasDerivedCategory _
  let F := modulePullback B B' f
  let : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B B' f).choose
  let af := modulePullbackDirectImageAdjunction B B' f
  let ag := modulePullbackDirectImageAdjunction B T g
  let ab := towerExtendRestrictAdjunction.{w,w,w} K g.structureMap
  let : (towerExtendScalars.{w,w,w} K g.structureMap).Additive := ab.left_adjoint_additive
  obtain ⟨i, c, v, hi⟩ := affineObstruction_transfer_terms s g a t h
  obtain ⟨l, hl⟩ := affineObstruction_tower_source t g.structureMap
  let d := cotangentTransferComplexMap.{w} s t f a h
  have hd : IsIso d := affineObstruction_inverse_transfer s t f a h
  obtain ⟨j, hj⟩ := affineObstruction_cochain_factor i (cotangentCochainComplexOfSheafMap.{w} s)
    d c v l (towerCotangentBaseChange.{w,w,w} K t g.structureMap)
    (cotangentTransferComplexMap.{w} s r g a hr) (cotangentComplex_isZero_pos.{w,w,w} K r) (by
      intro n
      let k := (ringedToposCotangentSimplicialMap_exists.{w} s r g a hr).choose.app (op ⦋n⦌)
      let u := (ringedToposCotangentSimplicialMap_exists.{w} s t f a h).choose.app (op ⦋n⦌)
      refine ⟨_, _, _, (X(s,n)).hom, (af.homEquiv _ _).symm u, (ag.homEquiv _ _).symm k,
        (X(t,n)).inv, (X(r,n)).inv, cotangentTransferComplexMap_degree s t f a h n,
        cotangentTransferComplexMap_degree s r g a hr n, ?_⟩
      rw [hl]
      exact hi n)
  exact ⟨j, v, hj⟩

end HodgeAtoms.Stack
