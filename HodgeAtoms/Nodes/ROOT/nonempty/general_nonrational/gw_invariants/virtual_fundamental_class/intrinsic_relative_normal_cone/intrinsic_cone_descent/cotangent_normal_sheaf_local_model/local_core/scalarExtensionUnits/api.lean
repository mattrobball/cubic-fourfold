module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarExtensionUnits
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarExtensionUnits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.zeroTransfer
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped MonObj CartesianMonoidalCategory

set_option backward.isDefEq.respectTransparency false in
theorem scalarExtensionUnitsPointed {S B : Scheme.{0}} {Z : StackInGroupoids.{0}}
    {πZ : StackInGroupoids.Hom Z (schemeStack B)}
    {D : Type*} [Category* D] {P : Z.toSchPseudofunctor.CoGrothendieck ⥤ D}
    (E : ScalarExtensionData Z πZ P) (h : B ⟶ S) :
    ∃ (A : PointedContractingA1Action (schemeStack B) Z πZ (schemeStackMap h))
      (v : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
        P.obj x ⟶ P.obj ⟨x.base, (A.m x.base s).obj x.fiber⟩),
      (∀ x s, ∃ f : E.m x s ⟶ (A.m x.base s).obj x.fiber,
        v x s = E.unit x s ≫ P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map f)) ∧
      (∀ {x y : Z.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Γ(y.base, ⊤)),
        P.map k ≫ v y s = v x (k.base.appTop s) ≫ P.map (normalActionScaledArrow A k s)) ∧
      quotientScalarCarrierLaws (P := P) h A v ∧
    ∀ L : ∀ z : (schemeStack B).toSchPseudofunctor ⟶ Z.toSchPseudofunctor,
        (∀ x, P.obj x ⟶ P.obj ((Pseudofunctor.CoGrothendieck.map (πZ ≫ z)).obj x)) → Prop,
      L E.zeroSec (fun x => E.unit x 0 ≫ P.map (E.o x)) →
      L A.zeroSection (fun x => v x 0 ≫ P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
        ((A.zeroIso x.base).hom.app x.fiber))) := by
  refine Exists.elim (scalarExtensionCoherence E h) fun A hA => ?_
  refine Exists.elim hA fun hz hA' => ?_
  refine Exists.elim hA' fun eta hA'' => ?_
  refine Exists.elim hA''.2 fun theta hTheta => ?_
  have htheta := hTheta.1
  have h1 := hTheta.2.1
  have hmu := hTheta.2.2.2
  let v : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
      P.obj x ⟶ P.obj ⟨x.base, (A.m x.base s).obj x.fiber⟩ :=
    fun x s => E.unit x s ≫ P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
      (theta x.base s x.fiber).inv)
  have hvdef : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
      v x s = E.unit x s ≫ P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
        (theta x.base s x.fiber).inv) := fun _ _ => rfl
  obtain ⟨hv, hnat⟩ := scalarExtensionUnitsNat E h A eta hA''.1 theta htheta v hvdef
  refine ⟨A, v, hv, hnat, ?_,
    scalarExtensionUnitsZero E h A E.zeroSec hz E.o theta hTheta.2.2.1 v hvdef⟩
  change (∀ (x : Z.toSchPseudofunctor.CoGrothendieck),
      v x 1 = P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
        ((A.unitIso x.base).hom.app x.fiber))) ∧
    (∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s t : Γ(x.base, ⊤)),
      v x (s * t) ≫ P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
        ((A.assocIso x.base s t).hom.app x.fiber)) =
      v x t ≫ v ⟨x.base, (A.m x.base t).obj x.fiber⟩ s)
  refine ⟨?_, ?_⟩
  · intro x
    exact scalarExtensionUnitsUnit E h A theta h1 v hvdef x
  · intro x s t
    exact scalarExtensionUnitsMul E h A eta hA''.1 theta hmu v hvdef hnat x s t

end HodgeAtoms.Stack.CotangentLocal
