module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_data
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.base_change

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Pretriangulated
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false
local notation "sl(" Z ")" => StackOver.ofSlice (MarkedConeSlice.F Z) (MarkedConeSlice.hF Z)
  (MarkedConeSlice.hStk Z)

/-- The structure map of a slice of `X` is the composite with the equivalence to `X` of the structure map through any
stack `B` under `X`. -/
theorem MarkedConeSlice.toBase_eq {S : Scheme.{0}} {X B : StackOver S} (Z : MarkedConeSlice X) (p : StackOver.Hom X B) :
    Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp Z.e.hom p.left) B.toBase = (sl(Z)).toBase := by
  let j : Z.e.hom ≫ X.toBase ≅ (sl(Z)).toBase :=
    Bicategory.whiskerLeftIso Z.e.hom Z.overBase.symm ≪≫ (α_ Z.e.hom Z.e.inv (sl(Z)).toBase).symm ≪≫
      Bicategory.whiskerRightIso Z.e.unit.symm (sl(Z)).toBase ≪≫
      Bicategory.leftUnitor (a := (sl(Z)).X.toSchPseudofunctor) (b := (schemeStack S).toSchPseudofunctor) (sl(Z)).toBase
  let g : StackOver.Hom (sl(Z)) X := StackOver.Hom.mk' Z.e.hom (fun T x =>
    Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S)
      ((CategoryTheory.Cat.Hom.toNatIso
        (CategoryTheory.Pseudofunctor.StrongTrans.isoApp j (LocallyDiscrete.mk (op T)))).hom.app x))
  exact Over.w (g ≫ p)

/-- The equivalence from a slice of `X` to `X` is an equivalence on fibres. -/
theorem MarkedConeSlice.isFiberwiseEquiv {S : Scheme.{0}} {X : StackOver S} (Z : MarkedConeSlice X) :
    StackInGroupoids.Hom.IsFiberwiseEquiv (X := (sl(Z)).X) (Y := X.X) Z.e.hom :=
  (StackInGroupoids.Hom.isFiberwiseEquiv_iff (X := (sl(Z)).X) (Y := X.X) Z.e.hom).mpr (fun T => by
    have h : (Z.e.appEquivalence ⟨op T⟩).functor.IsEquivalence := inferInstance
    rwa [Bicategory.Equivalence.appEquivalence_functor] at h)

/-- The base changes to schemes of the map from a slice of `X` to an algebraic stack under `X` are Deligne-Mumford and
locally of finite type. -/
theorem MarkedConeSlice.baseChange {S : Scheme.{0}} {X B : StackOver S} (Z : MarkedConeSlice X) (p : StackOver.Hom X B)
    (hB : IsAlgebraicStack B.X) :
    let f : StackInGroupoids.Hom (sl(Z)).X B.X := Z.e.hom ≫ p.left
    (∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) B.X),
      IsDeligneMumford (twoFibreProductStack f t) ∧
        dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
          (⟨twoFibreProductStack f t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} f t⟩ : StackOver T)) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack ⟨(sl(Z)).X, Pseudofunctor.StrongTrans.vcomp f B.toBase⟩ :=
  sliceModel_baseChange (M := sl(Z)) (Z.e.hom ≫ p.left) (Z.toBase_eq p) Z.hM.1 Z.hM.2.2 hB

end HodgeAtoms.Stack
