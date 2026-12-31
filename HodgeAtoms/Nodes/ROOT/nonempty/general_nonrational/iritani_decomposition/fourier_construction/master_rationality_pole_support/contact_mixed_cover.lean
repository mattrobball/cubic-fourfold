module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_restricted_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_word_of_mixed_chern.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinity_gysin_chern

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_euler_transport

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.ContactCoverLine

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_orbit_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cover_of_orbit_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_mixed_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_orbit_points
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api

public noncomputable section
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open CategoryTheory.CartesianMonoidalCategory

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite Limits TopologicalSpace
open Bundle
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj MonoidalCategory

namespace HodgeAtoms

attribute [local instance high] Pi.mulAction SubMulAction.mulAction

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Pull back a comparison with a constant object along a map of stacks,
retaining the original comparison components on the nose. -/
def contact_chart_whisker {C : Type*} [Category* C]
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}} (α : F ⟶ G) (β : G ⟶ H)
    {J : Type*} [Category* J] {R : H.CoGrothendieck ⥤ J} {t : J}
    (ρ : map β ⋙ R ⟶ (Functor.const _).obj t) :
    map (α ≫ β) ⋙ R ⟶ (Functor.const _).obj t where
  app x := ρ.app ((map α).obj x)
  naturality x y f := by
    have h := (Pseudofunctor.CoGrothendieck.mapCompIso α β).hom.naturality f
    change (map (α ≫ β)).map f ≫ eqToHom rfl =
      eqToHom rfl ≫ (map β).map ((map α).map f) at h
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
    simp only [Functor.comp_map, h]
    exact ρ.naturality ((map α).map f)

attribute [local irreducible] stackActionQuotientSlicePresentation

/-- The marked section over an arbitrary good pair induces the orbit comparison
for the pullback of the quotient line along an inverse chart. -/
theorem contact_chart_orbit_input {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F.val)
    {X₀ : Scheme.{0}} (x₀ : X₀ ⟶ S) [act : ModObj (T).X (Over.mk x₀)]
    (L : InvertibleSheaf X₀)
    (lin : CoherentLinearizationGeneral (G := (T).X) x₀ L.obj)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ Over.mk x₀ ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (rep : F.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk x₀))) :
    let X := Over.mk x₀
    let U := a.pair.torsorObject.E
    letI := a.pair.action
    let W := (Over.map a.pair.quotient.hom).obj Y
    let z := stackActionQuotientForget T F A
    let Q := stackActionQuotient T F A
    let P := stackActionQuotientSlicePresentation T F A
    let W' := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W' ⋙ Pseudofunctor.CoGrothendieck.forget _
    let χ := (actionQuotientUnderlyingTestMarking T F A).val
    let Sec := fun x : Q.X.toSchPseudofunctor.CoGrothendieck =>
      {s : (R.obj x).base ⟶ ((torsorTotalSpace T).obj (R.obj x)).X // s ≫ (torsorTotalProjection T).app (R.obj x) = 𝟙 _}
    let ev := fun x (s : Sec x) =>
      let V := (R.obj x).base
      let y := coherentEquivariantMap_at T A ((torsorTotalSpace T).obj (R.obj x))
        V s.val (W'.obj x).fiber
      let h := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}) => K.obj ⟨op V⟩) rep
      (show V ⟶ X from ((eqToHom h).toFunctor.obj y).down.as)
    ∀ (B₀ : StackFiniteLocallyFreeModule Q.X),
    ContactTorsorLine (Q := Q.X) T (Over.mk x₀) L lin R χ ev B₀ →
    ∀ (yr : StackOver.Hom (a.mixed z) (schemeOverStack W))
      (g : StackInGroupoids.Hom (schemeStack W.left) (a.mixed z).X),
    (∀ V (x : (schemeStack W.left).toSchPseudofunctor.obj V),
      (yr.left.app V).toFunctor.obj ((g.app V).toFunctor.obj x) = x) →
    IsPullback cover (fst U X)
      (Over.homMk Y.hom rfl : W ⟶ a.pair.quotient) a.pair.torsorObject.π →
    MixedAssociatedBundleQuotientChart a F A X W rep cover yr →
    let b := g.vcomp (a.toQuotient z).left
    let E := B₀.pullback ((map b).obj ⟨W.left, ⟨⟨𝟙 W.left⟩⟩⟩)
    ContactOrbitInput T cover E.obj L.obj
      (ModObj.smul (M := (T).X) (X := Over.mk x₀)).left (snd (T).X (Over.mk x₀)).left
      (contactLineIso (Over.mk x₀) act L lin) := by
  let := a.pair.action
  refine fun B₀ hB yr g hg hpb hchart => ?_
  let V := (a.pair.torsorObject.E ⊗ Over.mk x₀).left
  let y := (g.app ⟨op V⟩).toFunctor.obj ⟨⟨cover.left⟩⟩
  have hy : ((yr.left.app ⟨op V⟩).toFunctor.obj y).down.as = cover.left :=
    congrArg (fun t => t.down.as) (hg ⟨op V⟩ ⟨⟨cover.left⟩⟩)
  obtain ⟨ρ, σ, hs, hp, hq⟩ :=
    contact_chart_section a F A (Over.mk x₀) Y cover rep yr hpb hchart y hy
  as_aux_lemma =>
    refine contact_orbit_line T x₀ L lin _ _ _ B₀ hB cover
      (g.vcomp (a.toQuotient (stackActionQuotientForget T F A)).left)
      ⟨a.pair.quotient, a.pair.torsorObject⟩
      (contact_chart_whisker g (a.toQuotient (stackActionQuotientForget T F A)).left ρ)
      ⟨σ, hs⟩ (fst a.pair.torsorObject.E (Over.mk x₀))
      (snd a.pair.torsorObject.E (Over.mk x₀)).left ?_ ?_
    · exact hp
    · exact hq

/-- The line over a scheme chart respects original torus translation provided
every translated representative lifts to the coordinate torus. -/
theorem contact_chart_cover_line {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    {X₀ : Scheme.{0}} (x₀ : X₀ ⟶ S) [IsSeparated (Over.mk x₀).hom] [LocallyOfFiniteType (Over.mk x₀).hom] [QuasiCompact (Over.mk x₀).hom]
    (act : ModObj (T₀).X (Over.mk x₀)) (L : InvertibleSheaf X₀)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X₀ x₀ act L.obj)
    (f : T ⟶ T₀) (s : ℕ) (Y : Over a.pair.quotient.left) :
    letI := act
    letI : ModObj (T).X (Over.mk x₀) := Mod.scalarRestriction f.hom.hom (Over.mk x₀)
    let Z := schemeActionEquivariantChowStack T (Over.mk x₀) (𝟙 T)
    let z := stackActionQuotientForget T Z.stack Z.action
    let U := a.pair.torsorObject.E
    letI := a.pair.action
    let W := (Over.map a.pair.quotient.hom).obj Y
    ∀ (B₀ : StackFiniteLocallyFreeModule (stackActionQuotient T Z.stack Z.action).X),
    ContactTargetChart f (Over.mk x₀) L lin B₀ →
    ∀ (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (cover : U ⊗ Over.mk x₀ ⟶ W)
      (rep : Z.stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk x₀)))
      (yr : StackOver.Hom (a.mixed z) (schemeOverStack W))
      (g : StackInGroupoids.Hom (schemeStack W.left) (a.mixed z).X),
    (∀ V (x : (schemeStack W.left).toSchPseudofunctor.obj V),
      (yr.left.app V).toFunctor.obj ((g.app V).toFunctor.obj x) = x) →
    IsPullback cover (fst U (Over.mk x₀))
      (Over.homMk Y.hom rfl : W ⟶ a.pair.quotient) a.pair.torsorObject.π →
    MixedAssociatedBundleQuotientChart a Z.stack Z.action (Over.mk x₀) W rep cover yr →
    ContactOrbitPointLift (I := ℂˣ) (D := Over.mk (𝟙 S)) T f.hom.hom cover
      (contactTranslatedU coordinates) (contactTranslatedX (Over.mk x₀) act) contactTranslatedT →
    let b := g.vcomp (a.toQuotient z).left
    let E := B₀.pullback ((map b).obj ⟨W.left, ⟨⟨𝟙 W.left⟩⟩⟩)
    ∀ (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W.left E.obj),
      ContactCoverLine (Over.mk x₀) act L lin s U W coordinates cover ⟨E.obj, hM⟩ := by
  let := act
  let : ModObj (T).X (Over.mk x₀) := Mod.scalarRestriction f.hom.hom (Over.mk x₀)
  let := a.pair.action
  refine fun B₀ ht coordinates cover rep yr g hg hpb hchart pts hM => ?_
  obtain ⟨lin', hlin, hB⟩ := ht
  let Z := schemeActionEquivariantChowStack T (Over.mk x₀) (𝟙 T)
  refine contact_cover_of_orbit_law x₀ act L lin f s a.pair.torsorObject.E
    ((Over.map a.pair.quotient.hom).obj Y) coordinates cover ⟨_, hM⟩ lin' ?_ pts ?_
  · exact hlin
  · exact contact_chart_orbit_input a Z.stack Z.action x₀ L lin' Y cover rep B₀ hB yr g hg hpb hchart

/-- Identify the mixed scheme line on the orbit cover with its change of representative. -/
theorem contact_mixed_cover
    (X : SmoothProjectiveComplexVariety) (act : ModObj (T₀).X X.over)
    (L : InvertibleSheaf X.over.left)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X.over.left X.over.hom act L.obj)
    (f : T ⟶ T₀) (hf : f = TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
    (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)) ≫
  TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
    (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
      (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)) :
    letI := act
    letI : ModObj (T).X X.over := Mod.scalarRestriction f.hom.hom X.over
    let Z := schemeActionEquivariantChowStack T X.over (𝟙 T)
    let z := stackActionQuotientForget T Z.stack Z.action
    ∀ (B₀ : StackFiniteLocallyFreeModule (stackActionQuotient T Z.stack Z.action).X),
      (∀ x t, (B₀.pullback x).rank t = 1) →
      ContactTargetChart f X.over L lin B₀ →
    ∀ (s : ℕ) (v d : ℤ) (hc : d - v < ((s + 1 : ℕ) : ℤ)),
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    let B := a.pair.quotient
    let U := a.pair.torsorObject.E
    letI := a.pair.action
    ∀ (Y : Over B.left)
      (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (labels : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (cover : U ⊗ X.over ⟶ (Over.map B.hom).obj Y)
      (rep : Z.stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
      (yr : StackOver.Hom (a.mixed z) (schemeOverStack ((Over.map B.hom).obj Y))),
      (∀ u : ComplexPoint U, ∀ j : Fin (s + 1),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ a.pair.openTorsor.eps).left.appTop (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))))) →
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := U))
        (((show T ⟶ T from 𝟙 T).hom.hom ▷ X.over) ≫ ModObj.smul (M := (T).X) (X := X.over))
        a.pair.torsorObject.π Y cover →
      MixedAssociatedBundleQuotientChart a Z.stack Z.action X.over
        ((Over.map B.hom).obj Y) rep cover yr →
      (∀ V, (yr.left.app V).toFunctor.IsEquivalence) →
      let W := (Over.map B.hom).obj Y
      ∃ (D : StackFiniteLocallyFreeModule (schemeStack W.left)) (M : InvertibleSheaf W.left),
        (∀ x t, (D.pullback x).rank t = 1) ∧
        Nonempty ((D.pullback ⟨W.left, ⟨⟨𝟙 W.left⟩⟩⟩).obj ≅ M.obj) ∧
        Nonempty ((stackFiniteLocallyFree_pullback (a.toQuotient z).left B₀).carrier ≅
          (stackFiniteLocallyFree_pullback yr.left D).carrier) ∧
        ContactCoverLine X.over act L lin s U W coordinates cover M := by
  let := act
  let : ModObj (T).X X.over := Mod.scalarRestriction f.hom.hom X.over
  refine fun B₀ hr ht s v d hc Y coordinates labels cover rep yr hcoord halg hchart he => ?_
  let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
  let := a.pair.action
  let Z := schemeActionEquivariantChowStack T X.over (𝟙 T)
  let z := stackActionQuotientForget T Z.stack Z.action
  obtain ⟨g, hg, hrD, hM, hIso⟩ := contact_mixed_inverse (a.toQuotient z).left yr.left he B₀ hr
  refine ⟨stackFiniteLocallyFree_pullback (g.vcomp (a.toQuotient z).left) B₀,
    ⟨_, hM⟩, hrD, ⟨Iso.refl _⟩, hIso, ?_⟩
  refine @contact_chart_cover_line _ _ a _ X.over.hom (inferInstanceAs (IsSeparated X.over.hom)) (inferInstanceAs (LocallyOfFiniteType X.over.hom)) (inferInstanceAs (QuasiCompact X.over.hom)) act L lin f s Y B₀ ht coordinates cover rep yr g hg
    ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp halg).1 hchart ?_ hM
  exact contact_orbit_points X.over act f hf s v d hc Y coordinates labels cover hcoord halg

end HodgeAtoms
