module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_extension
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.scalar_chain

/-!
# Scalar chains of a coherent extension

The chain representatives of a coherent scalar Picard extension are compared with the pushforwards
along the maps of truncations.
-/

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}}

set_option quotPrecheck false in
local notation "pur[" O "]" => (multiplicativeScalarRestrictionSection (O).obj).toFunctor
set_option quotPrecheck false in
local notation "PresentedBy[" J ", " O ", " H ", " h ", " d "]" =>
  ((H).reindex (multiplicativeScalarRestrictionSection (O).obj).toFunctor).Hom
    (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d))
    (PicardStackDiagram.reindexTransition
      (multiplicativeScalarRestrictionSection (O).obj).toFunctor h)
    (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj d))
set_option quotPrecheck false in
local notation "ScalarIsos[" O ", " H ", " η ", " d "]" =>
  ∀ (U : _) (s : (O).obj.obj (op U)),
    ((H).diagram.map ((Grothendieck.ι (scalarMonoids (O).obj) (op U)).map
      (show (SingleObj.star ((O).obj.obj (op U))) ⟶ SingleObj.star ((O).obj.obj (op U)) from
        s)).toLoc).toFunctor ⋙ ((η).toStrongTrans.app ⟨op U⟩).toFunctor ≅
      ((η).toStrongTrans.app ⟨op U⟩).toFunctor ⋙ moduleScalar (d).hom U s
set_option quotPrecheck false in
local notation "Pushforward[" J ", " O ", " d ", " e "]" =>
  (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d)).Hom
    (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj e))
    (quotientPicardRestriction J _) (quotientPicardRestriction J _)


/-- A single family of scalar comparison isomorphisms presents the diagrams of a coherent scalar
extension, and every chain representative is a scalar chain for it. -/
@[blueprint "coherent_extension_scalar_chains"]
theorem CoherentScalarPicardExtension.exists_scalarChains {X D : Type*} [Category* X] [Category* D]
    {T : X ⥤ Arrow (SheafOfModules.{w} O)} {Q : X ⥤ D} {E : ScalarPicardExtensionData T Q}
    (hE : CoherentScalarPicardExtension E) :
    ∃ (σ : ∀ K : X, ScalarIsos[O, (E.diagram K), (E.comparison K), (T.obj K)])
      (hσ : ∀ K : X, ScalarPresentationLaws (T.obj K) (E.diagram K) (E.transition K)
        (E.comparison K) (σ K)),
      ∀ {K L : X} (f : K ⟶ L), ∃ (g : Pushforward[J, O, (T.obj K), (T.obj L)])
        (hg : IsAdditiveQuotientPushforward J ((SheafOfModules.toSheaf O).mapArrow.map (T.map f)) g)
        (mod : Pseudofunctor.StrongTrans.Modification
          (((E.chain f).reindex pur[O]).comp (E.comparison L)).toStrongTrans
          ((E.comparison K).comp g).toStrongTrans),
        IsScalarChain hg (hσ K) (hσ L) (E.chain f) mod := by
  obtain ⟨σ, h₁, h₂⟩ := hE.compatible
  have hσ : ∀ K : X, ScalarPresentationLaws (T.obj K) (E.diagram K) (E.transition K)
      (E.comparison K) (σ K) := h₁
  refine ⟨σ, hσ, fun {K L} f => ?_⟩
  obtain ⟨g, mod, hg, hI, hm, hgen⟩ := h₂ f
  refine ⟨g, hg, mod, hI, hm, fun b s {W} x p => ?_⟩
  obtain ⟨_, hgen⟩ := hgen b.unop s
  have e : ∀ (y : (E.diagram K).diagram.obj ⟨(pur[O]).obj b⟩)
      (q : (((E.comparison K).toStrongTrans.app ⟨b⟩).toFunctor.obj y).torsor.sheaf.obj.obj (op W)),
      presentationSectionMap hg mod hI y q = _ := fun y q =>
    congrArg (sliceQuotientSectionMap ((presentationSquareIso mod hI b).inv.app y) W)
      (pushforwardSectionOf_eq _ _ _ (hg.app_eq b.unop) _ W q)
  exact (congrArg (sliceQuotientSectionMap (((E.comparison L).toStrongTrans.app
    ⟨b⟩).toFunctor.map _) W) (e _ _)).trans ((hgen x W p).trans
      (congrArg ((presentationGenerators (T.obj L) (E.diagram L) (E.transition L) (E.comparison L)
        (σ L) (hσ L)).gen b s _) (e x p).symm))

end HodgeAtoms.Stack
