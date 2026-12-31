module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.presentation_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w u' v'

namespace PicardStackMorphism

open scoped CategoryTheory.Pseudofunctor.StrongTrans CategoryTheory.Bicategory

variable {B : Type u} [Category.{v} B] {P Q L : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'}}
variable {M : ∀ X, MonoidalCategory (P.obj X)}
  {N : ∀ X, MonoidalCategory (Q.obj X)}
  {O : ∀ X, MonoidalCategory (L.obj X)}
  {S : ∀ X, letI := M X; SymmetricCategory (P.obj X)}
  {T : ∀ X, letI := N X; SymmetricCategory (Q.obj X)}
  {U : ∀ X, letI := O X; SymmetricCategory (L.obj X)}
  {R : ∀ {X Y} (f : X ⟶ Y), letI := M X; letI := M Y; (P.map f).toFunctor.Monoidal}
  {R' : ∀ {X Y} (f : X ⟶ Y), letI := N X; letI := N Y; (Q.map f).toFunctor.Monoidal}
  {R'' : ∀ {X Y} (f : X ⟶ Y), letI := O X; letI := O Y; (L.map f).toFunctor.Monoidal}

/-- The identity is a right unit for composition up to isomorphism. -/
theorem comp_id_isIsomorphic (a : PicardStackMorphism P Q M N S T R R') :
    (a.comp id).IsIsomorphic a := by
  refine ⟨Pseudofunctor.StrongTrans.Hom.as
    (Pseudofunctor.StrongTrans.rightUnitor a.toStrongTrans).hom, fun X => ?_, fun X => ?_⟩
  · exact (inferInstance : IsIso (ρ_ (a.toStrongTrans.app X)).hom)
  · letI := M X; letI := N X; letI := S X; letI := T X
    letI := a.braided X
    exact (inferInstance : NatTrans.IsMonoidal
      (a.toStrongTrans.app X).toFunctor.rightUnitor.hom)

/-- Changing the first factor of a composite along an invertible monoidal modification, with the
components written out. -/
private theorem exists_modification_precomp {a a' : PicardStackMorphism P Q M N S T R R'}
    {b : PicardStackMorphism Q L N O T U R' R''} {c : PicardStackMorphism P L M O S U R R''}
    (e : Pseudofunctor.StrongTrans.Modification a.toStrongTrans a'.toStrongTrans)
    (he : ∀ X, IsIso (e.app X))
    (hm : ∀ X, letI := M X; letI := N X; letI := S X; letI := T X
      letI := a.braided X; letI := a'.braided X
      NatTrans.IsMonoidal (e.app X).toNatTrans)
    (E : Pseudofunctor.StrongTrans.Modification (a'.comp b).toStrongTrans c.toStrongTrans)
    (hE : ∀ X, IsIso (E.app X))
    (hmE : ∀ X, letI := M X; letI := O X; letI := S X; letI := U X
      letI := (a'.comp b).braided X; letI := c.braided X
      NatTrans.IsMonoidal (E.app X).toNatTrans) :
    ∃ F : Pseudofunctor.StrongTrans.Modification (a.comp b).toStrongTrans c.toStrongTrans,
      (∀ X, IsIso (F.app X)) ∧
      (∀ X, letI := M X; letI := O X; letI := S X; letI := U X
        letI := (a.comp b).braided X; letI := c.braided X
        NatTrans.IsMonoidal (F.app X).toNatTrans) ∧
      ∀ X x, (F.app X).toNatTrans.app x =
        (b.toStrongTrans.app X).toFunctor.map ((e.app X).toNatTrans.app x) ≫
          (E.app X).toNatTrans.app x := by
  refine ⟨Pseudofunctor.StrongTrans.Modification.vcomp
    (Pseudofunctor.StrongTrans.whiskerRight (η := a.toStrongTrans) (θ := a'.toStrongTrans)
      (Pseudofunctor.StrongTrans.Hom.of e) b.toStrongTrans).as E,
    fun X => ?_, fun X => ?_, fun X x => rfl⟩
  · haveI := he X
    exact IsIso.comp_isIso' (inferInstance : IsIso (e.app X ▷ b.toStrongTrans.app X)) (hE X)
  · letI := M X; letI := N X; letI := O X; letI := S X; letI := T X; letI := U X
    letI := a.braided X; letI := a'.braided X; letI := b.braided X; letI := c.braided X
    haveI := hm X
    haveI : NatTrans.IsMonoidal
        (F₁ := (a'.toStrongTrans.app X).toFunctor ⋙ (b.toStrongTrans.app X).toFunctor)
        (F₂ := (c.toStrongTrans.app X).toFunctor) (E.app X).toNatTrans := hmE X
    exact (inferInstance : NatTrans.IsMonoidal
      (Functor.whiskerRight (e.app X).toNatTrans (b.toStrongTrans.app X).toFunctor ≫
        (show (a'.toStrongTrans.app X).toFunctor ⋙ (b.toStrongTrans.app X).toFunctor ⟶
          (c.toStrongTrans.app X).toFunctor from (E.app X).toNatTrans)))

end PicardStackMorphism

open MonoidalCategory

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


variable {d e : Arrow (SheafOfModules.{w} O)} {m : d ⟶ e}
  {H K : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))} {h : H.Transition}
  {k : K.Transition} {η : PresentedBy[J, O, H, h, d]} {κ : PresentedBy[J, O, K, k, e]} {g : Pushforward[J, O, d, e]}
  {σ : ScalarIsos[O, H, η, d]} {σ' : ScalarIsos[O, K, κ, e]}


/-- A morphism of the presented diagrams compared with the pushforward along a map of arrows of
modules: the invertible monoidal modification to the pushforward carries the generators of the
source to those of the target. -/
@[blueprint "is_scalar_chain"]
structure IsScalarChain (hg : IsAdditiveQuotientPushforward J
      ((SheafOfModules.toSheaf O).mapArrow.map m) g)
    (hσ : ScalarPresentationLaws d H h η σ) (hσ' : ScalarPresentationLaws e K k κ σ')
    (cc : H.Hom K h k)
    (mod : Pseudofunctor.StrongTrans.Modification ((cc.reindex pur[O]).comp κ).toStrongTrans
      (η.comp g).toStrongTrans) : Prop where
  isIso : ∀ X, IsIso (mod.app X)
  monoidal : ∀ X, letI := (H.reindex pur[O]).monoidal X
    letI := (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj e)).monoidal X
    letI := (H.reindex pur[O]).symmetric X
    letI := (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj e)).symmetric X
    letI := ((cc.reindex pur[O]).comp κ).braided X
    letI := (η.comp g).braided X
    NatTrans.IsMonoidal (mod.app X).toNatTrans
  gen : ∀ (b : Cᵒᵖ) (s : O.obj.obj b) {W : Over b.unop} (x : H.diagram.obj ⟨(pur[O]).obj b⟩)
    (p : (presentationGenerators d H h η σ hσ).sec b W x),
    (presentationGenerators e K k κ σ' hσ').map
        ((cc.toStrongTrans.naturality
          (show (pur[O]).obj b ⟶ (pur[O]).obj b from (Grothendieck.ι (scalarMonoids O.obj) b).map
            (show SingleObj.star (O.obj.obj b) ⟶ SingleObj.star (O.obj.obj b) from
              s)).toLoc).hom.toNatTrans.app x)
        (presentationSectionMap hg mod isIso _
          ((presentationGenerators d H h η σ hσ).gen b s x p)) =
      (presentationGenerators e K k κ σ' hσ').gen b s _ (presentationSectionMap hg mod isIso x p)

/-- The pushforward along a map of arrows of modules lifts to the scalar presentations: there is a
morphism of the presented diagrams, compared with the pushforward by an invertible monoidal
modification whose section map carries the generators of the source to those of the target. -/
@[blueprint "scalar_chain_of_pushforward"]
theorem exists_scalarChain_of_pushforward
    (hg : IsAdditiveQuotientPushforward J ((SheafOfModules.toSheaf O).mapArrow.map m) g)
    (hκ : PicardStackDiagram.IsEquivalence κ)
    (hHc : H.MonoidalCoherences h) (hKc : K.MonoidalCoherences k)
    (hσ : ScalarPresentationLaws d H h η σ) (hσ' : ScalarPresentationLaws e K k κ σ') :
    ∃ (cc : H.Hom K h k) (mod : Pseudofunctor.StrongTrans.Modification
        ((cc.reindex pur[O]).comp κ).toStrongTrans (η.comp g).toStrongTrans),
      IsScalarChain hg hσ hσ' cc mod := by
  obtain ⟨κ', h₁, h₂⟩ := hκ
  obtain ⟨ε, hε, hmε⟩ := (PicardStackMorphism.comp_assoc_isIsomorphic (η.comp g) κ' κ).trans
    (((PicardStackMorphism.IsIsomorphic.refl (η.comp g)).comp h₂).trans
      (PicardStackMorphism.comp_id_isIsomorphic (η.comp g)))
  obtain ⟨τ, hτ⟩ := exists_scalarCompatibility_of_presentations hg ε hε ⟨κ', h₁, h₂⟩ hσ hσ' hmε
  obtain ⟨cc, t, ht, hmt, hcc⟩ := exists_scalarCompatibility_lift _ _ _ _ _ _ τ hHc hKc
  obtain ⟨mod, hI, hm, hmod⟩ :=
    PicardStackMorphism.exists_modification_precomp t ht hmt ε hε hmε
  refine ⟨cc, mod, ⟨hI, hm, fun b s {W} x p => ?_⟩⟩
  let tb := Cat.Hom.toNatIso (@asIso _ _ _ _ (t.app ⟨b⟩) (ht ⟨b⟩))
  have hs : ∀ (y : H.diagram.obj ⟨(multiplicativeScalarRestrictionSection O.obj).toFunctor.obj b⟩)
      (q : (presentationGenerators d H h η σ hσ).sec b W y),
      (presentationGenerators e K k κ σ' hσ').map (tb.hom.app y)
        (presentationSectionMap hg mod hI y q) = presentationSectionMap hg ε hε y q := by
    intro y q
    have h1 : sliceQuotientSectionMap ((presentationSquareIso ε hε b).hom.app y) W
        ((presentationGenerators e K k κ σ' hσ').map (tb.hom.app y)
          (presentationSectionMap hg mod hI y q)) =
        hg.sectionMap (U := b.unop) ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj y) W q :=
      (congrArg (fun f => sliceQuotientSectionMap f W (presentationSectionMap hg mod hI y q))
        (hmod ⟨b⟩ y)).symm.trans
        (sliceQuotientSectionMap_inv_hom ((presentationSquareIso mod hI b).app y) W _)
    exact (sliceQuotientSectionMap_hom_inv ((presentationSquareIso ε hε b).app y) W _).symm.trans
      (congrArg (sliceQuotientSectionMap ((presentationSquareIso ε hε b).inv.app y) W) h1)
  let ψ := (K.diagram.map (show (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj b ⟶
      (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj b from
    (Grothendieck.ι (scalarMonoids O.obj) b).map
      (show SingleObj.star (O.obj.obj b) ⟶ SingleObj.star (O.obj.obj b) from
        s)).toLoc).toFunctor.mapIso (tb.app x)
  have hinj : ∀ q q', (presentationGenerators e K k κ σ' hσ').map (j := W) ψ.hom q =
      (presentationGenerators e K k κ σ' hσ').map ψ.hom q' → q = q' := fun q q' hq =>
    (sliceQuotientSectionMap_hom_inv ((κ.toStrongTrans.app ⟨b⟩).toFunctor.mapIso ψ) W
      q).symm.trans ((congrArg (sliceQuotientSectionMap
        ((κ.toStrongTrans.app ⟨b⟩).toFunctor.mapIso ψ).inv W) hq).trans
      (sliceQuotientSectionMap_hom_inv ((κ.toStrongTrans.app ⟨b⟩).toFunctor.mapIso ψ) W q'))
  apply hinj
  refine ((presentationGenerators e K k κ σ' hσ').map_comp _ ψ.hom _).symm.trans ?_
  refine (congrArg (fun f => (presentationGenerators e K k κ σ' hσ').map f
    (presentationSectionMap hg mod hI _ ((presentationGenerators d H h η σ hσ).gen b s x p)))
    (hcc b s x)).trans ?_
  refine ((presentationGenerators e K k κ σ' hσ').map_comp _ _ _).trans ?_
  refine (congrArg ((presentationGenerators e K k κ σ' hσ').map ((τ.iso b s).hom.app x))
    (hs _ _)).trans ?_
  refine (hτ b s x p).trans ?_
  refine Eq.trans ?_ ((presentationGenerators e K k κ σ' hσ').map_gen b s (tb.hom.app x) _).symm
  exact congrArg ((presentationGenerators e K k κ σ' hσ').gen b s _) (hs x p).symm

end HodgeAtoms.Stack
