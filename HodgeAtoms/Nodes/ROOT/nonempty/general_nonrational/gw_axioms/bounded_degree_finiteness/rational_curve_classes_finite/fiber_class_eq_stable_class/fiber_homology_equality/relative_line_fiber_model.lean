module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeAtoms

/-- A genus-zero unmarked family over `T` whose curve is `P^1_T` with map `F` pulls back along any
`a : T₂ ⟶ T` over `S` to a family whose curve is `P^1_{T₂}` with map `F` composed with the base
change `P^1_{T₂} ⟶ P^1_T` of `a`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.fiber_homology_equality.relative_line_fiber_model"]
theorem relativeLineFiberModel
    {S Y : Scheme.{u}} (sY : Y ⟶ S)
    (T : Scheme.{u}) (q : T ⟶ S)
    (F : ℙ(Fin 2; T) ⟶ Y)
    (hF : F ≫ sY = ProjectiveSpace.toBase (Fin 2) T ≫ q)
    (ξ : Stack.MarkedMapObject sY q 0)
    (e : ξ.of.obj.curve.total ≅ ℙ(Fin 2; T))
    (heToBase : e.hom ≫ ProjectiveSpace.toBase (Fin 2) T = ξ.of.obj.curve.toBase)
    (heMapFst : e.inv ≫ ξ.of.obj.map ≫ pullback.fst sY q = F) :
    ∀ (T₂ : Over S) (a : T₂ ⟶ Over.mk q) (g : ℙ(Fin 2; T₂.left) ⟶ Y),
      g = pullback.map (terminal.from T₂.left) (terminal.from _)
          (terminal.from T) (terminal.from _) a.left (𝟙 _) (𝟙 _)
          (terminal.hom_ext _ _) (terminal.hom_ext _ _) ≫ F →
      ∃ e' : ℙ(Fin 2; T₂.left) ≅ ((Stack.markedMapPull sY 0 a).obj ξ).of.obj.curve.total,
        e'.hom ≫ ((Stack.markedMapPull sY 0 a).obj ξ).of.obj.curve.toBase =
          ProjectiveSpace.toBase (Fin 2) T₂.left ∧
        e'.hom ≫ ((Stack.markedMapPull sY 0 a).obj ξ).of.obj.map ≫
          pullback.fst sY T₂.hom = g := by
  intro T₂ a g hg
  -- The base-change map `ℙ(Fin 2; T₂.left) ⟶ ℙ(Fin 2; T)` appearing in `hg`.
  set bc : ℙ(Fin 2; T₂.left) ⟶ ℙ(Fin 2; T) :=
    pullback.map (terminal.from T₂.left) (terminal.from _)
      (terminal.from T) (terminal.from _) a.left (𝟙 _) (𝟙 _)
      (terminal.hom_ext _ _) (terminal.hom_ext _ _) with hbcdef
  -- Total space and structure map of the pulled-back curve, definitionally.
  have htotal : ((Stack.markedMapPull sY 0 a).obj ξ).of.obj.curve.total =
      pullback ξ.of.obj.curve.toBase a.left := rfl
  have htoBase : ((Stack.markedMapPull sY 0 a).obj ξ).of.obj.curve.toBase =
      pullback.snd ξ.of.obj.curve.toBase a.left := rfl
  -- The map of the pulled-back family, projected to `Y`.
  have hmapfst : ((Stack.markedMapPull sY 0 a).obj ξ).of.obj.map ≫
        pullback.fst sY T₂.hom =
      pullback.fst ξ.of.obj.curve.toBase a.left ≫ ξ.of.obj.map ≫
        pullback.fst sY q := by
    change (pullback.lift (pullback.fst ξ.of.obj.curve.toBase a.left ≫ ξ.of.obj.map)
      (pullback.snd ξ.of.obj.curve.toBase a.left)
      (by simp [ξ.of.obj.w, pullback.condition]) ≫
        (pullback.map (pullback.snd sY q) a.left sY T₂.hom
          (pullback.fst sY q) (𝟙 T₂.left) q (by simp [pullback.condition]) (by simp; exact a.w) :
          pullback (pullback.snd sY q) a.left ⟶ pullback sY T₂.hom)) ≫ _ = _
    simp
  -- `e.inv` also lies over `T`.
  have heInv : e.inv ≫ ξ.of.obj.curve.toBase = ProjectiveSpace.toBase (Fin 2) T := by
    rw [← heToBase, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  -- Base change of `ℙ(Fin 2; T)` along `a.left`, as in `projectiveSpaceBaseChangeIso`.
  set hBC : pullback (ProjectiveSpace.toBase (Fin 2) T) a.left ≅ ℙ(Fin 2; T₂.left) :=
    (pullbackSymmetry
      (pullback.fst (terminal.from (Over.mk q).left) (terminal.from _)) a.left).trans
      ((pullbackRightPullbackFstIso (terminal.from (Over.mk q).left)
          (terminal.from _) a.left).trans
        (pullback.congrHom (terminal.comp_from a.left) rfl)) with hBCdef
  have hom_over : hBC.hom ≫ ProjectiveSpace.toBase (Fin 2) T₂.left =
      pullback.snd (ProjectiveSpace.toBase (Fin 2) T) a.left := by
    rw [hBCdef]
    show ((pullbackSymmetry
        (pullback.fst (terminal.from (Over.mk q).left) (terminal.from _)) a.left).hom ≫
        (pullbackRightPullbackFstIso (terminal.from (Over.mk q).left)
          (terminal.from _) a.left).hom ≫
        (pullback.congrHom (terminal.comp_from a.left) rfl).hom) ≫
          pullback.fst (terminal.from T₂.left) (terminal.from _) =
      pullback.snd (pullback.fst (terminal.from (Over.mk q).left) (terminal.from _)) a.left
    simp only [Category.assoc, pullback.congrHom_hom, pullback.map, pullback.lift_fst,
      Category.comp_id, pullbackRightPullbackFstIso_hom_fst, pullbackSymmetry_hom_comp_fst]
  have hom_snd : hBC.hom ≫ pullback.snd (terminal.from T₂.left) (terminal.from _) =
      pullback.fst (ProjectiveSpace.toBase (Fin 2) T) a.left ≫
        pullback.snd (terminal.from T) (terminal.from _) := by
    rw [hBCdef]
    show ((pullbackSymmetry
        (pullback.fst (terminal.from (Over.mk q).left) (terminal.from _)) a.left).hom ≫
        (pullbackRightPullbackFstIso (terminal.from (Over.mk q).left)
          (terminal.from _) a.left).hom ≫
        (pullback.congrHom (terminal.comp_from a.left) rfl).hom) ≫
          pullback.snd (terminal.from T₂.left) (terminal.from _) =
      pullback.fst (pullback.fst (terminal.from (Over.mk q).left) (terminal.from _)) a.left ≫
        pullback.snd (terminal.from (Over.mk q).left) (terminal.from _)
    simp only [Category.assoc, pullback.congrHom_hom, pullback.map, pullback.lift_snd,
      Category.comp_id, pullbackRightPullbackFstIso_hom_snd]
    rw [pullbackSymmetry_hom_comp_snd_assoc]
  have hσ : hBC.inv ≫ pullback.snd (ProjectiveSpace.toBase (Fin 2) T) a.left =
      ProjectiveSpace.toBase (Fin 2) T₂.left := by
    rw [← hom_over, ← Category.assoc, hBC.inv_hom_id, Category.id_comp]
  -- The base-change map `bc` lies over `a.left`.
  have hbcToBase : bc ≫ ProjectiveSpace.toBase (Fin 2) T =
      ProjectiveSpace.toBase (Fin 2) T₂.left ≫ a.left := by
    rw [hbcdef]
    show pullback.map (terminal.from T₂.left) (terminal.from _)
        (terminal.from T) (terminal.from _) a.left (𝟙 _) (𝟙 _)
        (terminal.hom_ext _ _) (terminal.hom_ext _ _) ≫
          pullback.fst (terminal.from T) (terminal.from _) =
      pullback.fst (terminal.from T₂.left) (terminal.from _) ≫ a.left
    simp
  have hbc_snd : bc ≫ pullback.snd (terminal.from T) (terminal.from _) =
      pullback.snd (terminal.from T₂.left) (terminal.from _) := by
    rw [hbcdef]
    show pullback.map (terminal.from T₂.left) (terminal.from _)
        (terminal.from T) (terminal.from _) a.left (𝟙 _) (𝟙 _)
        (terminal.hom_ext _ _) (terminal.hom_ext _ _) ≫
          pullback.snd (terminal.from T) (terminal.from _) =
      pullback.snd (terminal.from T₂.left) (terminal.from _)
    simp
  -- `hBC.hom` followed by `bc` is the first projection of the pullback.
  have hBCbc : hBC.hom ≫ bc =
      pullback.fst (ProjectiveSpace.toBase (Fin 2) T) a.left := by
    apply pullback.hom_ext
    · show (hBC.hom ≫ bc) ≫ ProjectiveSpace.toBase (Fin 2) T =
        pullback.fst (ProjectiveSpace.toBase (Fin 2) T) a.left ≫
          ProjectiveSpace.toBase (Fin 2) T
      rw [Category.assoc, hbcToBase, ← Category.assoc, hom_over, ← pullback.condition]
    · exact calc (hBC.hom ≫ bc) ≫ pullback.snd (terminal.from T) (terminal.from _)
          = hBC.hom ≫ (bc ≫ pullback.snd (terminal.from T) (terminal.from _)) :=
            Category.assoc _ _ _
        _ = hBC.hom ≫ pullback.snd (terminal.from T₂.left) (terminal.from _) :=
            congrArg (hBC.hom ≫ ·) hbc_snd
        _ = pullback.fst (ProjectiveSpace.toBase (Fin 2) T) a.left ≫
              pullback.snd (terminal.from T) (terminal.from _) := hom_snd
  have hβ : hBC.inv ≫ pullback.fst (ProjectiveSpace.toBase (Fin 2) T) a.left = bc := by
    rw [← hBCbc, ← Category.assoc, hBC.inv_hom_id, Category.id_comp]
  -- The pullback of `e` along `a.left`.
  set ePB : pullback ξ.of.obj.curve.toBase a.left ≅
      pullback (ProjectiveSpace.toBase (Fin 2) T) a.left :=
    { hom := pullback.map _ _ _ _ e.hom (𝟙 _) (𝟙 _) (by simp [heToBase]) (by simp),
      inv := pullback.map _ _ _ _ e.inv (𝟙 _) (𝟙 _) (by simp [heInv]) (by simp),
      hom_inv_id := by
        apply pullback.hom_ext <;> simp,
      inv_hom_id := by
        apply pullback.hom_ext <;> simp } with hePBdef
  have ePBinv_fst : ePB.inv ≫ pullback.fst ξ.of.obj.curve.toBase a.left =
      pullback.fst (ProjectiveSpace.toBase (Fin 2) T) a.left ≫ e.inv := by
    rw [hePBdef]; simp
  have ePBinv_snd : ePB.inv ≫ pullback.snd ξ.of.obj.curve.toBase a.left =
      pullback.snd (ProjectiveSpace.toBase (Fin 2) T) a.left := by
    rw [hePBdef]; simp
  have heMapFst' : e.inv ≫ (ξ.of.obj.map ≫ pullback.fst sY q) = F := by
    rw [← Category.assoc]; exact heMapFst
  have key1 : (hBC.inv ≫ ePB.inv) ≫
        ((Stack.markedMapPull sY 0 a).obj ξ).of.obj.curve.toBase =
      ProjectiveSpace.toBase (Fin 2) T₂.left := by
    rw [htoBase, Category.assoc, ePBinv_snd]
    exact hσ
  have s2 : ePB.inv ≫ (((Stack.markedMapPull sY 0 a).obj ξ).of.obj.map ≫
        pullback.fst sY T₂.hom) =
      pullback.fst (ProjectiveSpace.toBase (Fin 2) T) a.left ≫
        (e.inv ≫ (ξ.of.obj.map ≫ pullback.fst sY q)) := by
    calc ePB.inv ≫ (((Stack.markedMapPull sY 0 a).obj ξ).of.obj.map ≫
          pullback.fst sY T₂.hom)
        = ePB.inv ≫ (pullback.fst ξ.of.obj.curve.toBase a.left ≫ ξ.of.obj.map ≫
            pullback.fst sY q) :=
          congrArg (ePB.inv ≫ ·) hmapfst
      _ = ePB.inv ≫ (pullback.fst ξ.of.obj.curve.toBase a.left ≫
            (ξ.of.obj.map ≫ pullback.fst sY q)) := by
          simp only [Category.assoc]
      _ = (ePB.inv ≫ pullback.fst ξ.of.obj.curve.toBase a.left) ≫
            (ξ.of.obj.map ≫ pullback.fst sY q) :=
          (Category.assoc _ _ _).symm
      _ = pullback.fst (ProjectiveSpace.toBase (Fin 2) T) a.left ≫
            (e.inv ≫ (ξ.of.obj.map ≫ pullback.fst sY q)) := by
          rw [ePBinv_fst, Category.assoc]
  have s1 : (hBC.inv ≫ ePB.inv) ≫ ((Stack.markedMapPull sY 0 a).obj ξ).of.obj.map ≫
        pullback.fst sY T₂.hom =
      hBC.inv ≫ (ePB.inv ≫ (((Stack.markedMapPull sY 0 a).obj ξ).of.obj.map ≫
        pullback.fst sY T₂.hom)) := by
    simp only [Category.assoc]
  have key2 : (hBC.inv ≫ ePB.inv) ≫ ((Stack.markedMapPull sY 0 a).obj ξ).of.obj.map ≫
        pullback.fst sY T₂.hom = g := by
    rw [s1, s2,
      ← Category.assoc hBC.inv (pullback.fst (ProjectiveSpace.toBase (Fin 2) T) a.left)
        (e.inv ≫ (ξ.of.obj.map ≫ pullback.fst sY q)), hβ, heMapFst']
    exact hg.symm
  refine ⟨hBC.symm.trans ePB.symm, key1, key2⟩

end HodgeAtoms
