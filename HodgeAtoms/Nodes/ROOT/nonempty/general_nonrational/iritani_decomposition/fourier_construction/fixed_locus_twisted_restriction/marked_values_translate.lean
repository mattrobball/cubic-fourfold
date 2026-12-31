module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_values_lift
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.action_at_point.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] stackActionQuotientSlicePresentation
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "H" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "V" => Over.mk (𝟙 S)
set_option quotPrecheck false in
local notation "b₀" => (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op V)

theorem markedValuesMotion {G K Y : Over S} [MonObj G] [MonObj K] [ModObj K Y]
    (φ : G ⟶ K) [IsMonHom φ] (x : V ⟶ Y) (h : ∀ k : V ⟶ K, k • x = x) :
    letI : ModObj G Y := Mod.scalarRestriction φ Y
    ∀ g : V ⟶ G, g • x = x := by
  let : ModObj G Y := Mod.scalarRestriction φ Y
  intro g
  refine Eq.trans ?_ (h (g ≫ φ))
  rw [Hom.smul_def, Hom.smul_def, Mod.scalarRestriction_smul, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonoidalLeftActionStruct.actionHomLeft]

theorem markedValuesFixed (Y : Over S) [ModObj (H).X Y] [a : ModObj (T).X Y]
    (ha : a = liftedTorusModObj Y) (x : V ⟶ Y) (h : ∀ k : V ⟶ (H).X, k • x = x) :
    ∀ g : V ⟶ (T).X, g • x = x := by
  rw [liftedTorusModObj_def] at ha
  subst a
  exact markedValuesMotion _ x h

theorem markedValuesTorsor (w : Pseudofunctor.CoGrothendieck (quotientSlice (T).X V))
    (hw : w.base = V) (s t : V ⟶ ((torsorTotalSpace T).obj w).X) :
    ∃ g : V ⟶ (T).X, lift g s ≫ ((torsorTotalSpace T).obj w).mod.smul = t := by
  obtain ⟨u,q⟩ := w
  change u = V at hw
  subst u
  have h : s ≫ q.π = t ≫ q.π := by
    apply Over.OverMorphism.ext
    simpa using (s ≫ q.π).w.trans (t ≫ q.π).w.symm
  obtain ⟨g,hg,-⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := (T).X) q.π s t h
  exact ⟨g,hg⟩

theorem markedValuesLabel {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F)
    (hF : ∀ u : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨u⟩))
    (Q : Mod (Over S) (T).X) (f : CoherentEquivariantMaps T A Q)
    (s t : V ⟶ Q.X) (g : V ⟶ (T).X) (hg : lift g s ≫ Q.mod.smul = t)
    (x y : A.action.obj ⟨b₀⟩)
    (hx : HEq x (coherentEquivariantMap_at T A Q V s f))
    (hy : HEq y (coherentEquivariantMap_at T A Q V t f)) :
    Nonempty ((A.action.map ⟨(⟨𝟙 _, g⟩ : b₀ ⟶ b₀)⟩).toFunctor.obj x ≅ y) := by
  obtain ⟨act,ha⟩ := A
  subst F
  subst t
  rw [eq_of_heq hx, eq_of_heq hy]
  exact coherentEquivariantMap_at_translate act hF f g s

theorem markedValuesTranslateAt (Y : SmoothProjectiveComplexVariety) (hT : IsSplitTorusOver T)
    [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) (g : V ⟶ (T).X) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∀ x : X.stack.val.obj ⟨op V⟩, ∃ k : V ⟶ (T).X,
      markedMapMark n i ((X.action.action.map ⟨(⟨𝟙 _, g⟩ : b₀ ⟶ b₀)⟩).toFunctor.obj x).obj =
        k • (show V ⟶ Y.over from markedMapMark n i x.obj) := by
  intro X x
  let g' : (yonedaGrp.obj T).obj (op V) := (yonedaGrp.obj T).singleObjFiber
    ((Grothendieck.map (Functor.whiskerRight (yonedaGrp.map (𝟙 T))
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map (⟨𝟙 _, g⟩ : b₀ ⟶ b₀))
  have h := markedMapMark_postcompAct T Y.over n V g'
    ((markedMapPull Y.over.hom n (𝟙 V)).obj x.obj) i
  rw [markedMapMark_pull, Category.id_comp] at h
  exact ⟨g', h⟩

theorem markedValuesTranslate (Y : SmoothProjectiveComplexVariety) (hT : IsSplitTorusOver T)
    [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let P := stackActionQuotientSlicePresentation T X.stack X.action
    ∀ (p : (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor.obj ⟨op S⟩)
      (_hp : HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g p = 𝟙 S)
      (x : X.stack.val.obj ⟨op V⟩) (_hx : markedValuesLift T X.stack X.action p x),
    let w := (sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor).obj ⟨S,p⟩
    ∀ (t : V ⟶ ((torsorTotalSpace T).obj w.base).X) (u : V ⟶ Y.over),
      markedMapMark n i x.obj = u → (∀ g : V ⟶ (T).X, g • u = u) →
      markedMapMark n i (coherentEquivariantMap_at T X.action ((torsorTotalSpace T).obj w.base)
        V t w.fiber).obj = u := by
  intro X P p hp x hx w t u hu hfix
  have hw : w.base.base = V := by
    refine (Functor.congr_obj P.2.property p.1).trans ?_
    obtain ⟨c,hc⟩ := markedValuesMk P.1 p hp
    change p.1.base = V
    rw [hc]
    rfl
  obtain ⟨s, ⟨e⟩⟩ := markedValuesLiftAt T X.stack X.action p x hx
  obtain ⟨g,hg⟩ := markedValuesTorsor w.base hw s t
  obtain ⟨j⟩ := markedValuesLabel X.action X.stack.property.1 _ w.fiber s t g hg _ _ HEq.rfl HEq.rfl
  obtain ⟨k,hk⟩ := markedValuesTranslateAt Y hT n β i g
    (coherentEquivariantMap_at T X.action ((torsorTotalSpace T).obj w.base) V s w.fiber)
  exact (markedMapMark_eq_of_hom n i j.inv.hom).trans
    (hk.trans
      ((congrArg (fun z : V ⟶ Y.over => k • z)
        ((markedMapMark_eq_of_hom n i e.hom.hom).trans hu)).trans (hfix k)))

end HodgeAtoms
