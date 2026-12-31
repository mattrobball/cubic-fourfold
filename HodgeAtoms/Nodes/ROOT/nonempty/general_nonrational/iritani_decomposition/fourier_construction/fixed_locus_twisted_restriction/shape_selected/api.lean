module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_mark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.thin_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.motion_iff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.punctured_infinite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_endpoint.api
import all HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization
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
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false
/-- A complex point with a central shape forces nilpotent output cap and
incidence with the target component on the coarse space. -/
theorem bigJFixed_shape_selected :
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
    ∀ (hT : IsSplitTorusOver T') (m : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)),
    let n := m+1
    let j := Fin.last m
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
    ∀ g : Σ t, effectiveNumericalCurveClasses F₀.over.hom × (Fin m → Fin t) ×
        (Fin t → effectiveNumericalCurveClasses Y.over.hom),
    IsBigJFixedShape Y F₀ i₀ (fam w) g →
    ∀ (M : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom Q.toStackOver (StackOver.ofAlgSpace M))
      (hc : coarseModuliSpaceDMStack Q.toStackOver I.isDM.1 I.isDM.2.1 I.isDM.2.2 M.left π.left),
    let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
      p (stableMapMarkedEvaluationOver Y T' hT n β (𝟙 T') j)
    let f := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark
    let a := (coarseModuliFactorOver I.isDM π hc f).val
    let cmp := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
    let ev := cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map a).hom
    IsNilpotent (localizedEquivariantChernCap Q
      (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' Q.stack X.stack
        Q.action X.action I.equivariant).left L) 1) ∧
    ∃ u q, Point.map i₀ q = ev u := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have motion := bigJFixed_motion_iff Y F₀ i₀ hfix b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro hT m β n j X Z p c I Q L hL pt q fam w g h M π hc mark f a cmp ev
  obtain ⟨A,b₀,_,_,hb,_,hm,hl,hr,_⟩ := (IsBigJFixedShape_iff Y F₀ i₀ _ _).mp h
  let l := A.of.obj.curve.marking (Fin.last g.1) ≫ A.of.obj.map ≫ pullback.fst _ _
  have eq : l ≫ i₀.left = (fam w).of.obj.curve.marking j ≫
      (fam w).of.obj.map ≫ pullback.fst _ _ := by
    rw [← hl, Category.assoc _ b₀, hm]
    simp only [l, Category.assoc]
  let t := IsLocalRing.closedPoint ℂ
  constructor
  · by_contra hn
    have mem := congrArg (fun z : S ⟶ Y.scheme => z t) eq
    have thin := (motion hT n β j I L hL w ⟨l t,mem⟩).mpr hn
    have : PrestableFamily A.of.obj.curve.toBase := A.of.obj.curve.prestableFamily
    have inf := bigJFixed_punctured_infinite A.of.obj.curve.toBase (𝟙 _)
      (by rw [show Set.range (𝟙 A.of.obj.curve.total) = Set.univ from
        Set.eq_univ_of_forall (fun y => ⟨y,rfl⟩), Set.compl_univ]; exact Set.finite_empty)
      (A.of.obj.curve.marking (Fin.last _) t)
    have hR : (Set.range b₀).Infinite :=
      (inf.image b₀.isClosedEmbedding.injective.injOn).mono (Set.image_subset_range _ _)
    exact hR ((hr.trans thin).symm ▸ Set.finite_singleton _)
  · let v := (inclFibre (F := I.stack.val) S (𝟙 S)).obj w
    let u : complexAlgebraicSpaceRealization.obj M :=
      ⟨((π.left.app ⟨op S⟩).toFunctor.obj v).down.as, π.str_app S v⟩
    have hz : (complexAlgebraicSpaceRealization.map a) u =
        complexAlgebraicSpaceSchemeMap Y.over (𝟙 _) (ev u) := (cmp.apply_symm_apply _).symm
    have he : a.left.hom.app (op S) u.val = (ev u).left ≫ 𝟙 Y.scheme :=
      congrArg (fun y : complexAlgebraicSpaceRealization.obj
        ((Over.post AlgSpace.ofScheme).obj Y.over) => (y.val : S ⟶ Y.over.left)) hz
    have he := he.trans (Category.comp_id (ev u).left)
    obtain ⟨α⟩ := (coarseModuliFactorOver I.isDM π hc f).property
    have hα := hom_eq (yoneda.obj Y.over.left) ((α.app ⟨op S⟩).toNatTrans.app v)
    have hl' : l ≫ i₀.left = (ev u).left :=
      eq.trans ((bigJFixed_component_mark Y hT n β I pt w j).symm.trans (hα.symm.trans he))
    have hbase : l ≫ F₀.over.hom = 𝟙 S := by
      rw [← Over.w i₀, ← Category.assoc, hl']
      exact Over.w (ev u)
    exact ⟨u,Over.homMk l hbase, Over.OverMorphism.ext hl'⟩

end HodgeAtoms
