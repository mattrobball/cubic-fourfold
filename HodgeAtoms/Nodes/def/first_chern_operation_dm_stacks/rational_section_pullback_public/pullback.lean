module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.inverse_image_subterminal_unique_section
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullbackUnit
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_representative

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

section construction

variable {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))


/-- The compatible family of a representative `(A, s)` of a rational section of `L`, read as a
morphism of presheaves of sets from the subterminal presheaf `Z_A` to the underlying presheaf of
sets of `L`. -/
def rationalSectionRepresentative.toSubterminalHom (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (r : rationalSectionRepresentative Y L) :
    denseOpenSubterminal Y r.denseOpen.val ⟶
      ((sheafCompose (etaleTopology Y.toSchPseudofunctor) (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj
        ((SheafOfModules.toSheaf _).obj
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj L))).obj where
  app V := TypeCat.ofHom fun h => r.sectionData.val (op ⟨V.unop, h.down.down⟩)
  naturality V V' g := by
    ext h
    let : Category (denseOpenEtaleSubcategory Y r.denseOpen) :=
      ObjectProperty.FullSubcategory.category _
    let a : denseOpenEtaleSubcategory Y r.denseOpen := ⟨V.unop, h.down.down⟩
    let b : denseOpenEtaleSubcategory Y r.denseOpen :=
      ⟨V'.unop, denseOpenEtale_mem_of_hom _ g.unop h.down.down⟩
    exact (Functor.sections_property r.sectionData
      (Quiver.Hom.op (ObjectProperty.homMk g.unop : b ⟶ a))).symm

/-- The same family as a morphism of sheaves of sets from the sheafified subterminal presheaf
`a Z_A` to the underlying sheaf of sets of `L` (sheafification adjunction). -/
def rationalSectionRepresentative.toSheafHom (r : rationalSectionRepresentative Y L) :
    (presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
        (denseOpenSubterminal Y r.denseOpen.val) ⟶
      (sheafCompose (etaleTopology Y.toSchPseudofunctor) (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj
        ((SheafOfModules.toSheaf _).obj
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj L)) :=
  ((sheafificationAdjunction (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).homEquiv _ _).symm
    (rationalSectionRepresentative.toSubterminalHom hY L r)


variable (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A))

/-- The pulled-back representative: for a representative `(A, s)` of a rational section of `L`,
the dense open `F⁻¹(A)` of `|X|` together with the family whose value on an étale object `W` of
`X` over `F⁻¹(A)` is the image of the unique section of `f⁻¹(a Z_A)` over `W` under
`f⁻¹(s) : f⁻¹(a Z_A) ⟶ f⁻¹|L|` followed by the unit `f⁻¹|L| ⟶ |f^*L|`. -/
def rationalSectionRepresentative.pullback (r : rationalSectionRepresentative Y L) :
    rationalSectionRepresentative X (rationalSectionPullbackTarget φ hX hY L) :=
  let H := inverseImage_denseOpenSubterminal_unique φ hX hY fPts hfPtsEq
    r.denseOpen.val r.denseOpen.property.1
  let Ψ := ((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.map
      (rationalSectionRepresentative.toSheafHom hY L r)).hom ≫
    rationalSectionPullbackUnit φ hX hY L
  let A' : {s : Set (dmFiniteTypeProperStacks.points X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) s} :=
    ⟨fPts ⁻¹' r.denseOpen.val,
      @Continuous.isOpen_preimage _ _ (dmFiniteTypeProperStacks.pointsTopology X)
        (dmFiniteTypeProperStacks.pointsTopology Y) fPts hfPts _ r.denseOpen.property.1,
      hPullDense _ r.denseOpen.property.1 r.denseOpen.property.2⟩
  rationalSectionRepresentative.mk A'
    ⟨fun W => Ψ.app (op W.unop.1) (Classical.choice (H W.unop.1 W.unop.2)).default, by
      intro W W' g
      let : Category (denseOpenEtaleSubcategory X A') :=
        ObjectProperty.FullSubcategory.category _
      let HW' := Classical.choice (H W'.unop.1 W'.unop.2)
      refine (NatTrans.naturality_apply Ψ (Quiver.Hom.op g.unop.hom) _).symm.trans ?_
      exact congrArg (Ψ.app (op W'.unop.1))
        (@Subsingleton.elim _ (@Unique.instSubsingleton _ HW') _ _)⟩



end construction

end HodgeAtoms.Stack
