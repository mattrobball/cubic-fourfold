module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_two_morphism_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_two_morphism_mate

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u w

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))


/-- Base change is compatible with an invertible change of the base map. -/
@[blueprint "dm_derived_base_change_two_morphism"]
theorem dmDerivedBaseChange_twoMorphism
    {X S T : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (g k : StackInGroupoids.Hom T S)
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := T.toSchPseudofunctor) (G := S.toSchPseudofunctor)) (g) (k))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T) :
    let P := StackInGroupoids.twoFiberProduct f g
    let V := StackInGroupoids.twoFiberProduct f k
    let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
    let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
    let pV : StackInGroupoids.Hom V X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k
    let qV : StackInGroupoids.Hom V T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f k
    ∀ (hP : IsDeligneMumford P) (hV : IsDeligneMumford V),
      ∃ (e : Bicategory.Equivalence P.toSchPseudofunctor V.toSchPseudofunctor)
        (v : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := P.toSchPseudofunctor) (G := T.toSchPseudofunctor)) (e.hom.vcomp qV) (q))
        (w : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := P.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (e.hom.vcomp pV) (p)),
        dmDerivedBaseChangeTwoMorphismTail f g k a hX hS hT hP hV e v w := by
  classical
  intro P V p q pV qV hP hV
  rcases dmDerivedBaseChangeTwoMorphismGeometry f g k a with ⟨e, v, w, hComm⟩
  refine ⟨e, v, w, ?_⟩
  exact dmDerivedBaseChangeTwoMorphismMate f g k a hX hS hT hP hV e v w hComm

end HodgeAtoms.Stack
