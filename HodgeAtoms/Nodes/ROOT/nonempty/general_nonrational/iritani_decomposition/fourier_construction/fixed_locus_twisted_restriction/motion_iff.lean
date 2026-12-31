module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stationary_mark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trivial_nonzero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isolated_moving
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.contact_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bounded_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nonisolated_stalk
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076»
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open Stack
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local irreducible] stackActionQuotientSlicePresentation
/-- A marking of infinite contact has nilpotent localized cotangent cap. -/
theorem bigJFixed_contact_nilpotent (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T') [ModObj (T').X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    ∀ (F : FppfSliceStack S)
      (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
      [ConnectedSpace (StackPoints (StackOver.ofSlice F.val F.property.1 F.property.2).X)],
    let A := trivialCoherentAction (yonedaGrp.obj T') F.val
    let G : AffineEquivariantDMStack ℂ 1 := ⟨F,A,hF⟩
    ∀ (α : A.action ⟶ X.action.action),
    let P := stackActionQuotient T' F A
    let Q := stackActionQuotient T' X.stack X.action
    let q := (stackActionQuotientMap T' F X.stack A X.action α).left
    ∀ (L : StackFiniteLocallyFreeModule Q.X), IsStableMapQuotientMarkedLine Y T' hT n β (𝟙 T') i L →
    let K := stackFiniteLocallyFree_pullback (Z := P.X) (Y := Q.X) q L
    let U := Over.mk (𝟙 S)
    ∀ (x : F.val.obj ⟨op U⟩),
    let v := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op U)
    let ξ : MarkedMapObject Y.over.hom (𝟙 S) n := ((α.app ⟨v⟩).toFunctor.obj x).obj
    ∀ (I : Y.over.left.IdealSheafData),
    Over.homMk I.subschemeι rfl ∈
      (fixedPointFunctor (T').X Y.over).obj (op (Over.mk (I.subschemeι ≫ Y.over.hom))) →
    ((I.comap (ξ.of.obj.map ≫ Limits.pullback.fst Y.over.hom (𝟙 S))).stalkIdeal
      (ξ.of.obj.curve.marking i (IsLocalRing.closedPoint ℂ)) = ⊥) →
    IsNilpotent (localizedEquivariantChernCap G K 1) := by
  intro X F hF inst A G α P Q q L hL K U x v ξ I hI hi
  have hK : ∀ z, ∀ t : z.base, (K.pullback z).rank t = 1 :=
    stackFiniteLocallyFree_pullback_rank q L 1
      (isStableMapQuotientMarkedLine_rank_one Y T' hT n β (𝟙 T') i L hL)
  obtain ⟨desc,hp⟩ := torsorQuotientCoconeDescent (𝟙 T') F F A (𝟙 _)
  obtain ⟨w⟩ := stackActionQuotientLabelledCell_exists T' F T' (Iso.refl T') _ _ rfl rfl
  obtain ⟨m,hm,h⟩ := bigJFixed_contact_cells Y hT n β i F α L hL x I hI hi w
  obtain ⟨B,hB,⟨e⟩⟩ := bigJFixed_bounded_character F hF hp K hK w x m hm h
  exact bigJFixed_fixed_line F hF hp B hB K hK e

/-- Characterize a moving end by isolation in the inverse image of the fixed component. -/
theorem bigJFixed_motion_iff :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left],
        IsTorusFixedComponent Y F₀ i₀ →
    ∀ b : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    ∀ (hT : IsSplitTorusOver T') (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (j : Fin n),
    let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    ∀ {Z : StackOver S} {p : StackOver.Hom Z X.toStackOver}
      {c : ConnectedComponents (StackPoints Z.X)} (I : FixedComponentLocalizationInclusion X p c),
    let Q := trivialEquivariantDMStack I.stack I.isDM 1
    ∀ (L : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X),
      IsStableMapQuotientMarkedLine Y T' hT n β (𝟙 T') j L →
    let pt := Over.mk (𝟙 S)
    let q := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
    let fam := fun x : I.stack.val.obj ⟨op pt⟩ =>
      (show MarkedMapObject Y.over.hom (𝟙 S) n from
        ((I.equivariant.app ⟨q⟩).toFunctor.obj x).obj)
    ∀ w : I.stack.val.obj ⟨op pt⟩,
    let ξ := fam w
    let C := ξ.of.obj.curve
    let Z := (ξ.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left
    let x := C.marking j (IsLocalRing.closedPoint ℂ)
    x ∈ Z → (connectedComponentIn Z x = {x} ↔
      ¬ IsNilpotent (localizedEquivariantChernCap Q
        (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' Q.stack X.stack
          Q.action X.action I.equivariant).left L) 1)) := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have test := bigJFixed_nonisolated_stalk Y F₀ i₀ hfix b
  have forward := bigJFixed_isolated_moving Y F₀ i₀ hfix b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro hT n β j X Z₀ p c I Q₀ L hL pt q fam w ξ C Z x hx
  refine ⟨forward hT n β j I L hL w,?_⟩
  intro hn
  by_contra h
  obtain ⟨D,hD,hd⟩ := test n ξ j hx h
  let : ConnectedSpace (StackPoints (StackOver.ofSlice I.stack.val I.stack.property.1
      I.stack.property.2).X) := fixedComponent_connectedSpace I.component.left c I.isComponent
  exact hn (bigJFixed_contact_nilpotent Y hT n β j I.stack I.isDM I.equivariant L hL w D hD hd)
end HodgeAtoms
